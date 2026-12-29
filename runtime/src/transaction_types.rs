use crate::Db;
use ledger::structure::{Intent, ProofMarker, ProofPreimageMarker, Signature, Transaction};
use transient_crypto::commitment::{Pedersen, PedersenRandomness, PureGeneratorPedersen};

pub type NativeIntent = Intent<Signature, ProofPreimageMarker, PedersenRandomness, Db>;

pub type ProvedNativeIntent = Intent<Signature, ProofMarker, PedersenRandomness, Db>;

pub type PublicProvedNativeIntent = Intent<Signature, ProofMarker, Pedersen, Db>;

pub type UnsealedTransaction = Transaction<Signature, ProofMarker, PedersenRandomness, Db>;

pub type SealedTransaction = Transaction<Signature, ProofMarker, PureGeneratorPedersen, Db>;
