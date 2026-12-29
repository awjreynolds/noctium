import Noctium.Types.Composite

namespace Noctium

def maxBytesLength : Nat := Types.defaultLimits.maxBytesLength

def maxPublicBytesLength : Nat := Types.maxPublicBytesLength

/-- Most fields of a contract, in three levels of segments. The hosts have the same limit. -/
def maxStateFields : Nat := 3375

/-- Numeric codecs, ledger values and cryptographic preimages have their own bounds. -/
def maxByteOperationLength : Nat := 1024

/-- Bound materialization by the distinct native input and instruction budgets. -/
def nativeInputLimit : Nat := 2048
def nativeOperandLimit : Nat := 4096
def maxByteSequenceOperationLength : Nat := 31 * nativeOperandLimit

/-- A literal materializes one node per byte, including implicit padding. -/
def maxByteLiteralLength : Nat := Types.defaultLimits.maxExpandedNodes

/-- Keep existing private bytewise bindings. Wider values use high-first FAB chunks. -/
def maxBytewiseInputLength : Nat := 34 * 31

/-- Number of canonical 31-byte Native chunks needed for a fixed byte value. -/
def bytesChunkCount (length : Nat) : Nat := (length + 30) / 31

/-- Width of one low-to-high 31-byte chunk, counting from the least significant chunk. -/
def bytesChunkWidth (length index : Nat) : Nat := min 31 (length - index * 31)

def maxCellBytes : Nat := 32_768

/-- The longest UTF-8 text that fits one ledger cell. -/
def maxOpaqueStringBytes : Nat :=
  let lengthHeader := 3
  let alignment := 1
  maxCellBytes - lengthHeader - alignment

def balanceMaximum : Nat := 2 ^ 128 - 1

end Noctium
