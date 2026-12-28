# Release Noctium for macOS arm64

No release exists yet. This page is for the person who builds one and for the person who checks one. It covers macOS on Apple silicon only. [Linux x86_64](linux-x86_64.md) has no release.

## Check a release that you downloaded

You need no account, no network and no extra program. Put these four files in one folder:

| File | What it is |
| --- | --- |
| `noctium-VERSION-macos-arm64.tar.xz` | the release |
| `install.sh` | a short script that checks and installs. Read it first |
| `noctium-VERSION.sha256` | the digests of the two files above |
| `noctium-VERSION.sha256.sig` | the signature on the digests |

Get the public key file `noctium-release.pub` from another place than the downloads, and compare its fingerprint with the published one. A key that comes with the archive proves nothing.

Check the signature and the digests with the programs that macOS ships:

```sh
ssh-keygen -Y verify -f /path/to/noctium-release.pub -I noctium-release -n noctium-release \
  -s noctium-VERSION.sha256.sig < noctium-VERSION.sha256
shasum -a 256 -c noctium-VERSION.sha256
```

Expect `Good "noctium-release" signature` with the published fingerprint, then `OK` twice. Now `install.sh` is the signed one. The second word is the folder with the downloads:

```sh
bash install.sh verify . /path/to/noctium-release.pub
bash install.sh install . /path/to/noctium-release.pub "$HOME/noctium"
```

Both unpack the archive beside the destination, so keep 5 GB free. They refuse:

- a machine other than macOS on Apple silicon, or a macOS older than the release needs
- a signature by another key, for another purpose or after the end date of the key
- an archive that is changed, cut short, absent or for another platform
- a release with a missing, additional or changed file or link, also when the signature is good
- a release that names another platform or version, or that lists open problems

A refusal starts with `REFUSED` and installs nothing. The script never replaces an existing folder.

Three files inside the release answer what it holds. `release.json` lists the versions, the source commit, Midnight's tags and each Rust crate. `CONTENTS.sha256` lists every file. `THIRD-PARTY-NOTICES.txt` holds the licences.

A good signature says who made the archive and that nobody changed it. It does not say that Noctium is correct, audited or approved by Midnight. Apple has not checked the programs. Download with `curl`. A browser marks the archive, the mark passes to each program, and macOS then shows a "Not Opened" dialog, because Apple has not notarized Noctium. The script refuses such an archive after the signature check and prints this command:

```sh
xattr -d com.apple.quarantine noctium-VERSION-macos-arm64.tar.xz
```

## Build a release

Use a clean checkout with elan, rustup with Rust 1.100.0, Node 24 from nodejs.org, jq, Python 3 and Xcode's command line tools. Keep 70 GB free.

```sh
scripts/release/release.sh
```

The command fetches the locked crates and the pinned parameters, builds Midnight's key tool if its record is absent, runs [the local build](local-install.md) and writes `build/release/noctium-VERSION-macos-arm64.tar.xz`. The version comes from `lakefile.lean`. The packing refuses:

- changes that no commit holds, and a script, template or profile that differs from the commit
- a missing part, or a program for another processor
- a path in the builder's home directory
- a parameter without its pinned digest
- a component without a licence text

It also refuses the parameters until Midnight's terms for them are in a file. Pass that file with `--parameter-terms FILE`. Its text goes into the notices.

To practise with a folder that has problems, run `python3 -B scripts/release/archive.py pack FOLDER OUTPUT --rehearsal`. The archive then has `rehearsal` in its name and its problems in `release.json`. The other scripts refuse it unless you pass `--rehearsal` first.

Run `scripts/release/check-local.sh` on the folder before you sign. Then compare with a second machine: `CONTENTS.sha256` must be the same there. Compare that file and not the archive, because another version of the compressor can write other bytes for the same content.

## Sign

The owner holds the key. Never put it in the repository, in CI or on the machine that builds.

```sh
scripts/release/sign.sh build/release /path/to/key
```

The script copies `install.sh` beside the archives, writes the digest list, signs the list and checks the result. It leaves the public file `noctium-release.pub`. Publish the fingerprint and this file on the site and in the repository, not only beside the downloads.

Create a key on a hardware token once, and a second one on a spare token that you keep elsewhere:

```sh
ssh-keygen -t ed25519-sk -O resident -O verify-required -C noctium-release -f noctium-release-key
```

Apple's `ssh-keygen` has no token support for this step and for signing. Install OpenSSH from Homebrew for the owner's machine. Apple's program does verify the signatures.

## Replace a key

`noctium-release.pub` holds one line for each key. A date in the options ends a key. The installer then refuses it:

```text
noctium-release namespaces="noctium-release",valid-before="20280101Z" sk-ssh-ed25519@openssh.com AAAA...
noctium-release namespaces="noctium-release" sk-ssh-ed25519@openssh.com AAAA...
```

The end date counts against the clock of the person who checks. After that day the old releases fail too, so sign the supported release again with the new key. For a stolen key, remove its line at once, publish the new file in both places and say which releases the thief could have signed.

## Why OpenSSH

| | OpenSSH `ssh-keygen -Y` | minisign | cosign |
| --- | --- | --- | --- |
| A stranger installs | nothing on macOS, usually nothing on Linux | one small program | one large program |
| Works offline | yes | yes | yes with a key. The form without a key needs Sigstore's root file |
| Hardware token | FIDO2 | none documented | PIV |
| End date and revocation | in the key file | none documented | own policy |

Sources: [ssh-keygen](https://man.openbsd.org/ssh-keygen), [minisign](https://jedisct1.github.io/minisign/), [cosign](https://docs.sigstore.dev/cosign/verifying/verify/).
