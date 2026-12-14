#![cfg(feature = "zkir-330")]

use noctium_runtime::opaque_stream::OpaqueBytesCompressStream;
use transient_crypto::{curve::Fr, hash::transient_commit};

fn bytes_of_length(length: usize, trailing_zero: bool) -> Vec<u8> {
    let mut bytes = (0..length)
        .map(|index| ((index * 131 + index / 7 + 19) % 256) as u8)
        .collect::<Vec<_>>();
    if trailing_zero && !bytes.is_empty() {
        *bytes.last_mut().unwrap() = 0;
    }
    bytes
}

fn one_shot_suffix_compress(bytes: &[u8]) -> Fr {
    if bytes.is_empty() {
        return Fr::from(0u64);
    }
    let mut encoded = bytes.to_vec();
    encoded.push(1);
    transient_commit(&encoded[..], Fr::from(encoded.len() as u64))
}

fn streamed_compress(bytes: &[u8], page_size: usize) -> anyhow::Result<Fr> {
    let mut stream = OpaqueBytesCompressStream::new(bytes.len())?;
    let mut end = bytes.len();
    while end > 0 {
        let start = end.saturating_sub(page_size);
        stream.absorb_page(start, &bytes[start..end])?;
        end = start;
    }
    stream.finish()
}

#[test]
fn reverse_page_stream_matches_pinned_suffix_compress_vectors() -> anyhow::Result<()> {
    let cases = [
        (0, false),
        (1, false),
        (30, false),
        (31, true),
        (32, false),
        (524_286, true),
        (1_048_576, true),
    ];

    for (length, trailing_zero) in cases {
        let bytes = bytes_of_length(length, trailing_zero);
        let expected = one_shot_suffix_compress(&bytes);
        let page_sizes: &[usize] = if length <= 32 {
            &[1, 2, 30, 31, 32]
        } else {
            &[30, 31, 32, 257, 16_384, 262_143]
        };
        for page_size in page_sizes {
            assert_eq!(
                streamed_compress(&bytes, *page_size)?,
                expected,
                "streamed suffix Compress mismatch for length {length} with page size {page_size}"
            );
        }
    }
    Ok(())
}

#[test]
fn reverse_page_stream_rejects_gaps_reordering_and_missing_pages() -> anyhow::Result<()> {
    let bytes = bytes_of_length(40, false);
    let mut stream = OpaqueBytesCompressStream::new(bytes.len())?;

    stream.absorb_page(20, &bytes[20..])?;
    assert!(stream.absorb_page(0, &bytes[..19]).is_err());
    assert!(stream.absorb_page(20, &bytes[20..]).is_err());
    assert!(stream.finish().is_err());

    assert!(OpaqueBytesCompressStream::new(1_048_577).is_err());
    Ok(())
}
