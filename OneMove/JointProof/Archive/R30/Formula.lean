import Initial
import Growth
import Caps
import Stable
import Transfer

namespace Ward.Params

variable (w : Params)

private theorem red_at (j i : Nat) (hj : j = 3*i) (hi : 0 < i) (hk : i < w.k) :
    w.row j = w.red (i*(2*w.x)) := by
  funext t
  unfold row
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_left (by omega),show j/3 = i by omega]

private theorem green_at (j i : Nat) (hj : j = 3*i+1) (hk : i+1 < w.k) :
    w.row j = w.green (i*(2*w.x)) := by
  funext t
  unfold row
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show j/3 = i by omega]

private theorem blue_at (j i : Nat) (hj : j = 3*i+2) (hk : i+1 < w.k) :
    w.row j = w.blue (i*(2*w.x)) := by
  funext t
  unfold row
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show j/3 = i by omega]

private theorem first_at : w.row 0 = w.first := by funext t; simp [row]

private theorem start_steps (j : Nat) (hj : j ≤ 3) :
    w.step (w.past j 3) (w.past j 2) (w.past j 1) (w.row j) := by
  have := w.hk
  have one := w.green_at 1 0 rfl (by omega)
  have two := w.blue_at 2 0 rfl (by omega)
  have three := w.red_at 3 1 rfl (by omega) (by omega)
  simp only [Nat.zero_mul, Nat.one_mul] at one two three
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · simpa [past,w.first_at] using w.initial
  · simpa [past,w.first_at,one] using w.second
  · simpa [past,w.first_at,one,two] using w.third
  · simpa [past,w.first_at,one,two,three] using w.fourth

private theorem middle_steps (j : Nat) (hj : 3 < j) (ht : j < 3*w.k-2) :
    w.step (w.past j 3) (w.past j 2) (w.past j 1) (w.row j) := by
  let i := (j-1)/3
  have hi : 0 < i := by unfold i; omega
  have hk : i+2 ≤ w.k := by unfold i; omega
  have hm := Nat.mul_le_mul_right (2*w.x) (by omega : 1 ≤ i)
  have hM := Nat.mul_le_mul_right (2*w.x) hk
  rw [Nat.add_mul] at hM
  have hd := Nat.dvd_mul_left (2*w.x) i
  have h₁ : 2*w.x ≤ i*(2*w.x) := by omega
  have h₂ : i*(2*w.x)+4*w.x ≤ w.L := by unfold L; omega
  unfold past
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  have h : j = 3*i+1 ∨ j = 3*i+2 ∨ j = 3*i+3 := by unfold i; omega
  rcases h with h|h|h
  · rw [w.green_at (j-3) (i-1) (by omega) (by omega),
        w.blue_at (j-2) (i-1) (by omega) (by omega),
        w.red_at (j-1) i (by omega) (by omega) (by omega),
        w.green_at j i (by omega) (by omega),
        Nat.sub_mul, Nat.one_mul]
    exact w.growGreen _ h₁ h₂ hd
  · rw [w.blue_at (j-3) (i-1) (by omega) (by omega),
        w.red_at (j-2) i (by omega) (by omega) (by omega),
        w.green_at (j-1) i (by omega) (by omega),
        w.blue_at j i (by omega) (by omega),
        Nat.sub_mul, Nat.one_mul]
    exact w.growBlue _ h₁ h₂ hd
  · rw [w.red_at (j-3) i (by omega) (by omega) (by omega),
        w.green_at (j-2) i (by omega) (by omega),
        w.blue_at (j-1) i (by omega) (by omega),
        w.red_at j (i+1) (by omega) (by omega) (by omega),
        Nat.add_mul, Nat.one_mul]
    exact w.growRed _ h₁ h₂ hd

private theorem late_steps (j : Nat) (hj : 3*w.k-2 ≤ j) :
    w.step (w.past j 3) (w.past j 2) (w.past j 1) (w.row j) := by
  have := w.hk
  unfold past
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  have g (l : Nat) (hl : l = 3*w.k-5) : w.row l = w.green (w.L-4*w.x) := by
    rw [w.green_at l (w.k-2) (by omega) (by omega), Nat.sub_mul, L,
      show 2*(2*w.x) = 4*w.x by omega]
  have b (l : Nat) (hl : l = 3*w.k-4) : w.row l = w.blue (w.L-4*w.x) := by
    rw [w.blue_at l (w.k-2) (by omega) (by omega), Nat.sub_mul, L,
      show 2*(2*w.x) = 4*w.x by omega]
  have r (l : Nat) (hl : l = 3*w.k-3) : w.row l = w.red (w.L-2*w.x) := by
    rw [w.red_at l (w.k-1) (by omega) (by omega) (by omega), Nat.sub_mul, Nat.one_mul, L]
  have hA (l : Nat) (hl : l = 3*w.k-2) : w.row l = w.A := by
    funext t
    unfold row
    rw [ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_left (by omega)]
  have hB (l : Nat) (hl : l = 3*w.k-1) : w.row l = w.B := by
    funext t
    unfold row
    rw [ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_left (by omega)]
  have hC (l : Nat) (hl : l = 3*w.k) : w.row l = w.C := by
    funext t
    unfold row
    rw [ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_left (by omega)]
  have hD (l : Nat) (hl : l = 3*w.k+1) : w.row l = w.D := by
    funext t
    unfold row
    rw [ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_left (by omega)]
  have hE (l : Nat) (hl : l ≥ 3*w.k+2) : w.row l = w.E := by
    funext t
    unfold row
    rw [ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega)]
  by_cases h : j = 3*w.k-2
  · rw [g (j-3) (by omega), b (j-2) (by omega), r (j-1) (by omega), hA j (by omega)]
    exact w.capA
  by_cases h : j = 3*w.k-1
  · rw [b (j-3) (by omega), r (j-2) (by omega), hA (j-1) (by omega), hB j (by omega)]
    exact w.capB
  by_cases h : j = 3*w.k
  · rw [r (j-3) (by omega), hA (j-2) (by omega), hB (j-1) (by omega), hC j (by omega)]
    exact w.capC
  by_cases h : j = 3*w.k+1
  · rw [hA (j-3) (by omega), hB (j-2) (by omega), hC (j-1) (by omega), hD j (by omega)]
    exact w.capD
  by_cases h : j = 3*w.k+2
  · rw [hB (j-3) (by omega), hC (j-2) (by omega), hD (j-1) (by omega), hE j (by omega)]
    exact w.capE
  by_cases h : j = 3*w.k+3
  · rw [hC (j-3) (by omega), hD (j-2) (by omega), hE (j-1) (by omega), hE j (by omega)]
    exact w.capF
  by_cases h : j = 3*w.k+4
  · rw [hD (j-3) (by omega), hE (j-2) (by omega), hE (j-1) (by omega), hE j (by omega)]
    exact w.capG
  rw [hE (j-3) (by omega), hE (j-2) (by omega), hE (j-1) (by omega), hE j (by omega)]
  exact w.steady

/-- Complete SG word including the transient. -/
theorem formula : sg w.moves = w.word := by
  apply w.transfer
  intro j
  by_cases h : j ≤ 3
  · exact w.start_steps j h
  by_cases h' : j < 3*w.k-2
  · exact w.middle_steps j (by omega) h'
  exact w.late_steps j (by omega)

end Ward.Params
