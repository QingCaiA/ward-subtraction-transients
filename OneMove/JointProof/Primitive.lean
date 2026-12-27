import Std

namespace Ward

/-- On an overlap of length at least x, the samples at 0 and x−1
force the shift between the two square waves to be a whole wavelength. -/
private theorem overlap {x t : Nat} (hx : 0 < x)
    (h : ∀ i, i < x → (x ≤ (i+t)%(2*x) ↔ x ≤ i%(2*x))) :
    2*x ∣ t := by
  have h₀ := h 0 hx
  rw [Nat.zero_add, Nat.zero_mod] at h₀
  have h₁ := h (x-1) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : x-1 < 2*x), ← Nat.add_mod_mod,
    Nat.mod_eq_of_lt (by omega : x-1 + t%(2*x) < 2*x)] at h₁
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- A rotation preserving a truncated square wave must fix the cut,
unless the block consists of a whole number of wavelengths. -/
theorem primitive {P x d : Nat} (hx : 0 < x) (hp : 4*x < P)
    (h : ∀ i, i < P → (x ≤ ((i+d)%P)%(2*x) ↔ x ≤ i%(2*x))) :
    (if 2*x ∣ P then 2*x else P) ∣ d := by
  let q := d%P
  have hq : q < P := Nat.mod_lt _ (by omega)
  have rot (i : Nat) (hi : i < P) :
      x ≤ ((i+q)%P)%(2*x) ↔ x ≤ i%(2*x) := by
    unfold q
    rw [Nat.add_mod_mod]
    exact h i hi
  by_cases hz : q = 0
  · have hd : P ∣ d := Nat.dvd_of_mod_eq_zero hz
    split
    · exact Nat.dvd_trans (by assumption) hd
    · exact hd
  have forward (hl : x ≤ P-q) : 2*x ∣ q := by
    apply overlap hx
    intro i hi
    have hiq := rot i (by omega)
    rwa [Nat.mod_eq_of_lt (by omega : i+q < P)] at hiq
  have backward (hl : x ≤ q) : 2*x ∣ P-q := by
    apply overlap hx
    intro i hi
    have hiq := (rot (i+(P-q)) (by omega)).symm
    rwa [show i+(P-q)+q = i+P by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i < P)] at hiq
  have h₁ : 2*x ∣ q := by
    apply forward
    by_cases hl : x ≤ q
    · have := Nat.le_of_dvd (by omega : 0 < P-q) (backward hl)
      omega
    · omega
  have h₂ := backward (by have := Nat.le_of_dvd (by omega : 0 < q) h₁; omega)
  have hw : 2*x ∣ P := by
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt hq)] using Nat.dvd_add h₁ h₂
  rw [ite_eq_left hw, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd d hw]
  exact Nat.mod_eq_zero_of_dvd h₁

end Ward

