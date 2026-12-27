import PureGame.Transfer

namespace Shift
open PureGame

/-- The local nine-move witnesses follow from the wall rule alone.
No periodicity, minimality or last-mismatch hypothesis is required. -/
theorem nine_direct {a : Nat} (ha : 7 ≤ a) {T P : Nat → Prop}
    (ht : ∀ t, T t ↔ t = a ∨ t = 2*a+1 ∨ t = 2*a+2 ∨ t = 2*a+3)
    (hp : IsLoss T P) :
    P (3*a+3) ∧ P (2*a) ∧ (¬ P (2*a+1)) ∧ (¬ P (2*a+2)) ∧
    P (5*a+1) ∧ P (5*a+2) ∧ P (5*a+3) ∧ (¬ P (2*a+3)) ∧ (¬ P (2*a+4)) := by
  have below : ∀ n, n < a → P n := by
    intro n hn
    apply (hp n).mpr
    rintro ⟨t, ht', htn, _⟩
    have := (ht t).mp ht'
    omega
  have early : ∀ n, a ≤ n → n < 2*a → ¬ P n := by
    intro n hl hu h
    exact (hp n).mp h ⟨a, (ht a).mpr (.inl rfl), hl, below _ (by omega)⟩
  have twice : P (2*a) := by
    apply (hp _).mpr
    rintro ⟨t, ht', htn, h⟩
    have := (ht t).mp ht'
    exact early (2*a-t) (by omega) (by omega) h
  -- A fixed long step covers each of two overlapping winning intervals.
  have left : ∀ n, 2*a+1 ≤ n → n ≤ 3*a → ¬ P n := by
    intro n hl hu h
    exact (hp n).mp h ⟨2*a+1, (ht _).mpr (by omega), hl, below _ (by omega)⟩
  have right : ∀ n, 2*a+3 ≤ n → n ≤ 3*a+2 → ¬ P n := by
    intro n hl hu h
    exact (hp n).mp h ⟨2*a+3, (ht _).mpr (by omega), hl, below _ (by omega)⟩
  have three : P (3*a+3) := by
    apply (hp _).mpr
    rintro ⟨t, ht', _, h⟩
    have := (ht t).mp ht'
    by_cases e : t = a
    · exact left (3*a+3-t) (by omega) (by omega) h
    · exact early (3*a+3-t) (by omega) (by omega) h
  -- From 4a+i subtract 2a+i to reach the losing heap 2a.
  have four : ∀ n, 4*a+1 ≤ n → n ≤ 4*a+3 → ¬ P n := by
    intro n hl hu h
    apply (hp n).mp h
    refine ⟨n-2*a, (ht _).mpr (by omega), by omega, ?_⟩
    rwa [show n-(n-2*a) = 2*a by omega]
  have five : ∀ n, 5*a+1 ≤ n → n ≤ 5*a+3 → P n := by
    intro n hl hu
    apply (hp n).mpr
    rintro ⟨t, ht', _, h⟩
    have := (ht t).mp ht'
    by_cases e : t = a
    · exact four (n-t) (by omega) (by omega) h
    · exact right (n-t) (by omega) (by omega) h
  exact ⟨three, twice, left _ (by omega) (by omega), left _ (by omega) (by omega),
    five _ (by omega) (by omega), five _ (by omega) (by omega),
    five _ (by omega) (by omega), right _ (by omega) (by omega),
    right _ (by omega) (by omega)⟩

end Shift
