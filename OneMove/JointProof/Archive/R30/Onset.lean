import Rows

namespace Ward.Params

variable (w : Params)

/-- Reduce the onset and the last mismatch to a single cut in one row. -/
private theorem cut (R : Nat → Nat → Prop) (q J T : Nat)
    (hT : T < w.P) (hq : q = J * w.P + (w.P - T))
    (after : ∀ j t, J < j → t < w.P → R (w.row j t) (w.E t))
    (inside : ∀ t, t < T → R (w.row J t) (w.E t))
    (bad : ¬ R (w.row J T) (w.E T)) :
    (∀ n, q ≤ n → R (w.word n) (w.tail n)) ∧
      ¬ R (w.word (q - 1)) (w.tail (q - 1)) := by
  have hp : 0 < w.P := by omega
  constructor
  · intro n hn
    unfold word tail
    have hm := Nat.mod_lt n hp
    have hd := Nat.div_add_mod n w.P
    have hj : J ≤ n / w.P := by
      apply Nat.le_of_not_lt
      intro h
      have hmul := Nat.mul_le_mul_right w.P (show n / w.P + 1 ≤ J by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / w.P)] at hmul
      omega
    rcases Nat.eq_or_lt_of_le hj with he|he
    · rw [← he]
      apply inside
      rw [← he, Nat.mul_comm w.P J] at hd
      unfold col
      omega
    · apply after _ _ he
      unfold col
      omega
  · have idx : q - 1 = w.P - 1 - T + J * w.P := by omega
    have hlt : w.P - 1 - T < w.P := by omega
    unfold word tail col
    rw [idx, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      show w.P - 1 - (w.P - 1 - T) = T by omega]
    exact bad

private theorem wave_block {i s : Nat} (hs : s < 2*w.x) :
    w.wave (i * (2*w.x) + s) = if s < w.x then 1 else 0 := by
  unfold wave
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

private theorem wave_small {t : Nat} (ht : t < w.x) : w.wave t = 1 := by
  unfold wave
  rw [Nat.mod_eq_of_lt (show t < 2*w.x by omega), ite_eq_left ht]

private theorem wave_prefix {t : Nat} (ht : w.L ≤ t) (ht' : t < w.L + w.x) :
    w.wave t = 1 := by
  have eq : t = w.k * (2*w.x) + (t - w.L) := by unfold L at *; omega
  rw [eq, w.wave_block (by omega), ite_eq_left (by omega)]

private theorem enough : 4*w.x ≤ w.L := by
  have h := Nat.mul_le_mul_right (2*w.x) w.hk
  unfold L
  omega

private theorem wave_end {t : Nat} (ht : w.L - w.x ≤ t) (ht' : t < w.L) :
    w.wave t = 0 := by
  have bound := w.enough
  have eq : t = (w.k - 1)*(2*w.x) + (t - (w.L - 2*w.x)) := by
    rw [Nat.sub_mul, Nat.one_mul]
    unfold L at *
    omega
  rw [eq, w.wave_block (by omega), ite_eq_right (by omega)]

private theorem wave_penult {t : Nat} (ht : w.L - 2*w.x ≤ t) (ht' : t < w.L - w.x) :
    w.wave t = 1 := by
  have bound := w.enough
  have eq : t = (w.k - 1)*(2*w.x) + (t - (w.L - 2*w.x)) := by
    rw [Nat.sub_mul, Nat.one_mul]
    unfold L at *
    omega
  rw [eq, w.wave_block (by omega), ite_eq_left (by omega)]

private theorem wave_early (hr : w.r = 0) :
    w.wave (w.P - 3*w.x) = 0 := by
  have eq : w.P - 3*w.x = (w.k - 2)*(2*w.x) + w.x := by
    rw [Nat.sub_mul]
    have := w.eq
    have := w.hp
    omega
  have := w.hx
  rw [eq, w.wave_block (by omega), ite_eq_right (by omega)]

private theorem row_red (t : Nat) :
    w.row (3*w.k-3) t = w.red (w.L - 2*w.x) t := by
  have := w.hk
  have eq : (3*w.k-3)/3 * (2*w.x) = w.L - 2*w.x := by
    rw [show (3*w.k-3)/3 = w.k - 1 by omega, Nat.sub_mul, Nat.one_mul]
    rfl
  unfold row
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_left (by omega), eq]

private theorem row_blue (t : Nat) :
    w.row (3*w.k-4) t = w.blue (w.L - 4*w.x) t := by
  have := w.hk
  have eq : (3*w.k-4)/3 * (2*w.x) = w.L - 4*w.x := by
    rw [show (3*w.k-4)/3 = w.k - 2 by omega, Nat.sub_mul]
    unfold L
    omega
  unfold row
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), eq]

private theorem div_E (hr : w.r = 0) (t : Nat) : w.E t = w.wave t := by
  unfold E fringe gap v
  split
  · exact (w.wave_small (by omega)).symm
  · split <;> first | rfl | omega

private theorem div_after (hr : w.r = 0) (j t : Nat) (hj : 3*w.k - 3 < j)
    (ht : t < w.P) : w.row j t = w.E t := by
  have hk := w.hk
  have len : w.L = w.P := by unfold L; have := w.eq; omega
  have small : t < w.x → w.wave t = 1 := fun h => w.wave_small h
  have last : w.L - w.x ≤ t → w.wave t = 0 := fun h => w.wave_end h (by omega)
  rw [w.div_E hr]
  unfold row
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · unfold A gap
    split
    · exact (small (by omega)).symm
    split
    · omega
    rw [ite_eq_left (by omega)]
  split
  · unfold B gap v u
    split
    · exact (small (by omega)).symm
    split
    · omega
    split
    · omega
    split
    · rfl
    split
    · omega
    rw [ite_eq_left (by omega)]
    exact (last (by omega)).symm
  split
  · unfold C u
    rw [ite_eq_right (by omega)]
    unfold fringe gap v
    split
    · exact (small (by omega)).symm
    split <;> first | rfl | omega
  split
  · unfold D fringe gap v
    split
    · exact (small (by omega)).symm
    split <;> first | rfl | omega
  · exact w.div_E hr t

private theorem nond_after (j t : Nat) (hj : 3*w.k + 1 < j) :
    w.row j t = w.E t := by
  unfold row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem row_D (t : Nat) : w.row (3*w.k + 1) t = w.D t := by
  have := w.hk
  unfold row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem row_B (t : Nat) : w.row (3*w.k - 1) t = w.B t := by
  have := w.hk
  unfold row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

theorem onsetG :
    (∀ n, w.qG ≤ n → w.word n = w.tail n) ∧ w.word (w.qG-1) ≠ w.tail (w.qG-1) := by
  have hp := w.hp
  have hx := w.hx
  have hk := w.hk
  have hr := w.hr
  have len : w.P = w.L + w.r := w.eq
  by_cases h : w.r = 0
  · apply w.cut Eq w.qG (3*w.k-3) (w.L-2*w.x) (by omega)
    · unfold qG
      rw [ite_eq_left h]
      omega
    · exact w.div_after h
    · intro t ht
      rw [w.row_red, w.div_E h]
      unfold red
      rw [ite_eq_left ht]
    · rw [w.row_red, w.div_E h, w.wave_penult (Nat.le_refl _) (by omega)]
      unfold red
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      decide
  · apply w.cut Eq w.qG (3*w.k+1) w.gap (by unfold gap; omega)
    · unfold qG gap
      rw [ite_eq_right h, show 3*w.k+2 = (3*w.k+1)+1 by omega,
        Nat.add_mul, Nat.one_mul]
      omega
    · intro j t hj _
      exact w.nond_after j t hj
    · intro t ht
      rw [w.row_D]
      unfold D E fringe
      rw [ite_eq_left ht, ite_eq_left ht]
    · rw [w.row_D]
      have hcut : w.gap < w.x - w.v := by unfold gap v; omega
      unfold D E fringe
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _),
        ite_eq_left hcut, ite_eq_left hcut]
      decide


private theorem red_zero (t : Nat) (ht : t < w.L) :
    w.red (w.L-2*w.x) t = 0 ↔ w.wave t = 0 := by
  have := w.enough
  unfold red
  split
  · rfl
  split
  · rw [w.wave_penult (by omega) (by omega)]
    decide
  · rw [w.wave_end (by omega) ht]

private theorem fringe_zero (t : Nat) : w.fringe 3 t = 0 ↔ w.E t = 0 := by
  unfold E fringe
  split
  · rfl
  split
  · decide
  · rfl

private theorem after_B_zero (j t : Nat) (hj : 3*w.k - 1 < j) :
    w.row j t = 0 ↔ w.E t = 0 := by
  have := w.hk
  unfold row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  split
  · unfold C
    split
    · have hu : w.u ≤ w.x := Nat.min_le_left _ _
      have hl := w.enough
      unfold E fringe v gap
      rw [ite_eq_right (by omega), ite_eq_right (by omega), w.wave_prefix (by omega) (by omega)]
      decide
    · exact w.fringe_zero t
  split
  · exact w.fringe_zero t
  · rfl

private theorem B_zero (t : Nat) (ht : t < w.L - w.x) :
    w.B t = 0 ↔ w.E t = 0 := by
  unfold B E fringe
  rw [ite_eq_left ht]
  split
  · rfl
  split
  · decide
  split
  · rw [w.wave_small (by omega)]
    decide
  · rfl

theorem onsetO :
    (∀ n, w.qO ≤ n → (w.word n = 0 ↔ w.tail n = 0)) ∧
      ¬ (w.word (w.qO-1) = 0 ↔ w.tail (w.qO-1) = 0) := by
  have hp := w.hp
  have hx := w.hx
  have hk := w.hk
  have hr := w.hr
  have hl := w.enough
  have len : w.P = w.L + w.r := w.eq
  by_cases h : w.r = 0
  · apply w.cut (fun g f => g = 0 ↔ f = 0) w.qO (3*w.k-4) (w.P-3*w.x) (by omega)
    · unfold qO
      rw [ite_eq_left h]
      omega
    · intro j t hj ht
      by_cases hred : j = 3*w.k-3
      · rw [hred, w.row_red, w.div_E h]
        exact w.red_zero _ (by omega)
      · rw [w.div_after h j t (by omega) ht]
    · intro t ht
      rw [w.row_blue, w.div_E h]
      unfold blue
      split
      · rw [w.wave_small (by omega)]
        decide
      · rw [ite_eq_left (by omega)]
    · rw [w.row_blue, w.div_E h, w.wave_early h]
      unfold blue
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      decide
  · apply w.cut (fun g f => g = 0 ↔ f = 0) w.qO (3*w.k-1) (w.L-w.x) (by omega)
    · unfold qO
      rw [ite_eq_right h]
      omega
    · intro j t hj _
      exact w.after_B_zero j t hj
    · intro t ht
      rw [w.row_B]
      exact w.B_zero t ht
    · rw [w.row_B]
      have hgap : ¬ (w.L-w.x < w.gap) := by unfold gap; omega
      have hv : ¬ (w.L-w.x < w.x-w.v) := by unfold v; omega
      have hu : 0 < w.u := by unfold u; omega
      unfold B E fringe
      rw [ite_eq_right hgap, ite_eq_right hgap, ite_eq_right hv, ite_eq_right hv,
        ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _), ite_eq_left (by omega),
        w.wave_end (Nat.le_refl _) (by omega)]
      decide

end Ward.Params

