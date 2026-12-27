import Noctium.Verification.ReuseScopes
import Noctium.Verification.ReuseStrip

/-! The compiler without reuse. Every definition here is the compiler's own with
one change: a read of the row cache or of the opened point cache finds nothing.
So each expression emits its rows again, however often it occurs. The kernel
checks every copied definition and equation. -/
namespace Noctium.Verification

open ReuseHelpers

set_option maxRecDepth 100000 in
reuse_free ReuseCache.cachedRow Backend.Zkir.lowerBody Backend.Zkir.lowerEntrypointBody

reuse_free boolGateTail pointChecks

reuse_free jubjubFromNative_shape jubjubToNative_shape encodeByte_shape toBytes_shape
  bytesFromChunks_shape fixedBytes_shape select_shape boolConstant_shape foreignConstant_shape
  foreignGenerator_shape foreignMul_shape encodeBytes32_shape persistentHash_shape
  alignedDigest_shape foreignToBytes_shape byteAt_shape reverse_shape slice_shape concat_shape
  foreignPoint_shape fromBytes32_shape fromBytesRow_shape foreignFromBytes_shape fresh_run

end Noctium.Verification
