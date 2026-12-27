import Rows

namespace Ward.Params
variable (w : Params)

theorem L_spec : 4*w.x ≤ w.L ∧ w.P = w.L + w.r ∧ 2*w.x ∣ w.L := by
  have := Nat.mul_le_mul_right (2*w.x) w.hk
  exact ⟨by unfold L; omega, w.eq, ⟨w.k, Nat.mul_comm _ _⟩⟩

private theorem wave_add (t : Nat) (m : Nat) (h : 2*w.x ∣ m) :
    w.wave (t+m) = w.wave t := by
  unfold wave
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

theorem wave_zero (t : Nat) (h : t < w.x) : w.wave t = 1 := by
  unfold wave
  rw [Nat.mod_eq_of_lt (by omega : t < 2*w.x), ite_eq_left h]

theorem wave_flip (t : Nat) : w.wave (t+w.x) + w.wave t = 1 := by
  have := w.hx
  unfold wave
  rw [← Nat.mod_add_mod]
  have h := Nat.mod_lt t (by omega : 0 < 2*w.x)
  by_cases h' : t%(2*w.x) < w.x
  · rw [Nat.mod_eq_of_lt (by omega : t%(2*w.x)+w.x < 2*w.x)]
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 2*w.x ≤ t%(2*w.x)+w.x),
      Nat.mod_eq_of_lt (by omega : t%(2*w.x)+w.x-2*w.x < 2*w.x)]
  split <;> omega

theorem near_wave (m t : Nat) (h : 2*w.x ∣ m) :
    (m ≤ t → t < m+w.x → w.wave t = 1) ∧
    (m+w.x ≤ t → t < m+2*w.x → w.wave t = 0) ∧
    (t < m → m ≤ t+w.x → w.wave t = 0) ∧
    (t+w.x < m → m ≤ t+2*w.x → w.wave t = 1) := by
  have a (i : Nat) (h₁ : m ≤ i) (h₂ : i < m+w.x) : w.wave i = 1 := by
    rw [show i = i-m+m by omega, w.wave_add _ _ h, w.wave_zero _ (by omega)]
  have b (i : Nat) (h₁ : i < m) (h₂ : m ≤ i+w.x) : w.wave i = 0 := by
    have := w.wave_flip i
    rw [a _ (by omega) (by omega)] at this
    omega
  refine ⟨a t, ?_, b t, ?_⟩
  · intro h₁ h₂
    have := w.wave_flip (t-w.x)
    rw [show t-w.x+w.x = t by omega,a (t-w.x) (by omega) (by omega)] at this
    omega
  · intro h₁ h₂
    have := w.wave_flip t
    rw [b _ (by omega) (by omega)] at this
    omega

end Ward.Params

