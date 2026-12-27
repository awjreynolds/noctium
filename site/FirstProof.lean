import Std

theorem maximum_reveals_inputs (left right : Nat)
    (hl : left ≤ 255) (hr : right ≤ 255)
    (sum : left + right = 510) :
    left = 255 ∧ right = 255 := by
  omega
