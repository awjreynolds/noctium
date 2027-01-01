pub(super) const MAX_EXPANDED_DEPTH: usize = 2 * COMPILER_EXPANDED_DEPTH;
const COMPILER_EXPANDED_DEPTH: usize = 256;

pub(super) fn function_depth(deepest: usize, parameters: usize) -> usize {
    3 * (deepest + parameters + 2)
}
