# Native guards

A guard decides whether a ZKIR instruction takes effect. This page once recorded a
trial with hand-written ZKIR 3.2.1 circuits. The trial and its circuits are removed.

These tests cover guards in compiled circuits on the current target:

- [Conditional writes](../../runtime/tests/conditional_writes.rs) check that guarded
  cell and map writes match the native activity.
- [Guarded reads](../../runtime/tests/guarded_reads.rs) check that inactive reads give
  the default value and that active reads bind the current native value.
