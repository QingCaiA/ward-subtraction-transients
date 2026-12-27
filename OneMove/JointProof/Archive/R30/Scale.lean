import Arithmetic

namespace Ward.Params

variable (w : Params)

private theorem closed_zero (hr : w.r = 0) :
    8*w.x*w.qO + 22*w.x*w.c = 3*w.c^2+43*w.x^2 ∧
    8*w.x*w.qG + 18*w.x*w.c = 3*w.c^2+31*w.x^2 := by
  have hk := w.hk
  have he := w.eq
  rw [hr,Nat.add_zero] at he
  have h₁ := Nat.mul_le_mul_right w.P (by omega : 4 ≤ 3*w.k)
  have h₂ := Nat.mul_le_mul_right w.P (by omega : 3 ≤ 3*w.k)
  have ho : w.qO + 4*w.P = 3*w.k*w.P + 3*w.x := by
    rw [qO,ite_eq_left hr,Nat.sub_mul]
    omega
  have hg : w.qG + 3*w.P = 3*w.k*w.P + 2*w.x := by
    rw [qG,ite_eq_left hr,Nat.sub_mul]
    omega
  unfold c
  constructor <;> grind

private theorem closed_open (hr : w.r ≠ 0) :
    8*w.x*w.qO + 22*w.x*w.c =
      3*w.c^2+43*w.x^2 + 4*(2*w.x-w.r)*(3*w.P-2*w.x) ∧
    8*w.x*w.qG + 12*w.r*w.P + 5*w.x^2 + 8*w.x*(w.x-w.r) =
      3*w.c^2+2*w.x*w.c := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hu := w.hr
  have he := w.eq
  have h₁ := Nat.mul_le_mul_right w.P (by omega : 1 ≤ 3*w.k)
  have h₂ := Nat.mul_le_mul_right w.P (by omega : 1 ≤ 3*w.k+2)
  have ho : w.qO + w.P = 3*w.k*w.P + w.x + w.r := by
    rw [qO,ite_eq_right hr,Nat.sub_mul]
    omega
  have hg : w.qG + (w.x-w.r) = (3*w.k+2)*w.P := by
    rw [qG,ite_eq_right hr]
    omega
  have er : (2*w.x-w.r)+w.r = 2*w.x := by omega
  have ep : (3*w.P-2*w.x)+2*w.x = 3*w.P := by omega
  unfold c
  constructor <;> grind

/-- Both transients are within a uniformly linear error of 3c²/(8x),
even with varying x. The outcome lower bound is exact on the collapsed branch. -/
theorem scale :
    3*w.c^2 + 43*w.x^2 ≤ 8*w.x*w.qO + 22*w.x*w.c ∧
    (3*w.c^2 + 43*w.x^2 = 8*w.x*w.qO + 22*w.x*w.c ↔ w.r = 0) ∧
    8*w.x*w.qO < 8*w.x*w.qG ∧
    8*w.x*w.qG + 5*w.x^2 < 3*w.c^2 + 2*w.x*w.c := by
  have hx := w.hx
  have hp := w.hp
  have hu := w.hr
  have lt := Nat.mul_lt_mul_of_pos_left w.bounds.2.1 (by omega : 0 < 8*w.x)
  by_cases hr : w.r = 0
  · obtain ⟨ho,hg⟩ := w.closed_zero hr
    have hm := Nat.mul_lt_mul_of_pos_left (by unfold c; omega : 2*w.x < w.c) hx
    rw [Nat.mul_left_comm] at hm
    simp only [Nat.pow_two,Nat.mul_assoc] at hg hm ⊢
    exact ⟨by simpa only [Nat.pow_two,Nat.mul_assoc] using Nat.le_of_eq ho.symm,
      iff_of_true (by simpa only [Nat.pow_two,Nat.mul_assoc] using ho.symm) hr,
      by simpa only [Nat.mul_assoc] using lt,by omega⟩
  · obtain ⟨ho,hg⟩ := w.closed_open hr
    have hm := Nat.mul_pos (by omega : 0 < 4*(2*w.x-w.r)) (by omega : 0 < 3*w.P-2*w.x)
    have hn := Nat.mul_pos (by omega : 0 < 12*w.r) (by omega : 0 < w.P)
    omega

end Ward.Params
