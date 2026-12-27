import Sources

/- How long does the new step remain invisible to the full encoded SG sequence? -/
namespace Shift

open PureGame
open scoped Classical

/-- On the first three row blocks, only the middle block is blue. -/
theorem initial_blue {T P : Nat → Prop} {a : Nat}
    (ht : Starts T a) (hp : IsLoss T P) {i : Nat} (hi : i < 3*a) :
    blue P a i ↔ a ≤ i ∧ i < 2*a := by
  have low : ∀ n, n < a → P n := by
    intro n hn
    apply (hp n).mpr
    rintro ⟨t,h,_,_⟩
    have := ht.2.2 t h
    omega
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm, Nat.lt_of_not_ge ?_⟩
    intro he
    exact (hp _).mp h ⟨a,ht.2.1,by omega,low _ (by omega)⟩
  · rintro ⟨hm,hu⟩
    exact ⟨hm,low _ (by omega)⟩

/-- Before the first source split reaches the blue column, any nonblue
    predecessor via the new step is already witnessed by a neighboring step. -/
theorem early_shadow {k i : Nat} (hk : 4 ≤ k)
    (ht : Starts (tri k) (2*k-1)) (hp : IsLoss (tri k) (loss (tri k)))
    (hi : i < 10*k-3) (hle : 4*k ≤ i)
    (hn : ¬ blue (loss (tri k)) (2*k-1) (i-4*k)) :
    Hit (tri k) (fun r => ¬ blue (loss (tri k)) (2*k-1) r) i := by
  have eq {r : Nat} (hr : r < 3*(2*k-1)) := initial_blue ht hp hr
  rw [eq (by omega : i-4*k < 3*(2*k-1))] at hn
  have e :
      (i-(4*k-1) < 3*(2*k-1) ∧ ¬(2*k-1 ≤ i-(4*k-1) ∧ i-(4*k-1) < 2*(2*k-1))) ∨
      (4*k+1 ≤ i ∧ i-(4*k+1) < 3*(2*k-1) ∧
        ¬(2*k-1 ≤ i-(4*k+1) ∧ i-(4*k+1) < 2*(2*k-1))) := by omega
  rcases e with ⟨hu,h⟩ | ⟨hl,hu,h⟩
  · exact ⟨4*k-1,.inr (.inl rfl),by omega, fun b => h ((eq hu).mp b)⟩
  · exact ⟨4*k+1,.inr (.inr rfl),hl, fun b => h ((eq hu).mp b)⟩

theorem source_split {k : Nat} (hk : 4 ≤ k) :
    (∀ n, n < 8*k-2 → loss (tri k) n = loss (quad k) n) ∧
    loss (tri k) (8*k-2) ∧ ¬ loss (quad k) (8*k-2) := by
  have h := (params k hk).first_divergence
  rw [← tri_moves hk, ← quad_moves hk,
    show 4*(params k hk).P-2*(params k hk).x = 8*k-2 by
      change 4*(2*k)-2*1 = _
      omega] at h
  refine ⟨fun n hn => congrArg (fun x => x = 0) (h.1 n hn),h.2.1,?_⟩
  unfold loss
  rw [h.2.2]
  decide +kernel

theorem equal_rows {k : Nat} (hk : 4 ≤ k)
    (ht : Starts (tri k) (2*k-1)) (i : Nat) (hi : i < 10*k-3) :
    state (tri k) (loss (tri k)) (2*k-1) i = state (quad k) (loss (quad k)) (2*k-1) i := by
  have b (j : Nat) (hj : j ≤ i) :
      blue (loss (tri k)) (2*k-1) j = blue (loss (quad k)) (2*k-1) j := by
    unfold blue
    rw [(source_split hk).1 _ (by omega)]
  have hit :
      Hit (tri k) (fun r => ¬ blue (loss (tri k)) (2*k-1) r) i ↔
      Hit (quad k) (fun r => ¬ blue (loss (quad k)) (2*k-1) r) i := by
    constructor
    · rintro ⟨t,hm,hle,hn⟩
      refine ⟨t,.inl hm,hle,?_⟩
      change ¬ blue (loss (quad k)) (2*k-1) (i-t)
      rwa [← b _ (by omega)]
    · rintro ⟨t,hm,hle,hn⟩
      change ¬ blue (loss (quad k)) (2*k-1) (i-t) at hn
      rw [← b _ (by omega)] at hn
      rcases hm with hm|rfl
      · exact ⟨t,hm,hle,hn⟩
      · exact early_shadow hk ht (lost (sg_spec ht.1)) hi hle hn
  unfold state
  rw [b i (Nat.le_refl i),hit]

/-- Exact common prefix and the two distinct entries immediately after it. -/
theorem first_difference {k : Nat} (hk : 4 ≤ k) :
    (∀ n, n < 130*k-33 →
      game (tri k) (loss (tri k)) (2*k-1) n = game (quad k) (loss (quad k)) (2*k-1) n) ∧
    game (tri k) (loss (tri k)) (2*k-1) (130*k-33) = 4 ∧
    game (quad k) (loss (quad k)) (2*k-1) (130*k-33) = 5 := by
  have ht : Starts (tri k) (2*k-1) := by
    unfold Starts Positive tri
    exact ⟨by intros; omega, .inl rfl, by intros; omega⟩
  have hu : Starts (quad k) (2*k-1) := by
    unfold Starts Positive quad tri
    exact ⟨by intros; omega, .inl (.inl rfl), by intros; omega⟩
  constructor
  · intro n hn
    unfold game
    by_cases hi : n/13 < 10*k-3
    · rw [equal_rows hk ht _ hi]
    have flat : ∀ r : Fin 6, ∀ a b : Fin 3, word a.val r.val = word b.val r.val := by decide +kernel
    exact flat ⟨n%13, by omega⟩ ⟨_,state_lt _ _ _ _⟩ ⟨_,state_lt _ _ _ _⟩
  rw [show 130*k-33 = 13*((8*k-2)+(2*k-1))+6 by omega, decode, read_column]
  refine ⟨(source_split hk).2.1,?_⟩
  have x : ¬ blue (loss (quad k)) (2*k-1) ((8*k-2)+(2*k-1)) := by
    unfold blue
    rw [Nat.add_sub_cancel]
    exact fun h => (source_split hk).2.2 h.2
  have y : Hit (quad k) (fun r => ¬ blue (loss (quad k)) (2*k-1) r) ((8*k-2)+(2*k-1)) := by
    refine ⟨4*k+1,.inl (.inr (.inr rfl)),by omega,?_⟩
    intro h
    have e := (initial_blue hu (lost (sg_spec hu.1))
      (show (8*k-2)+(2*k-1)-(4*k+1) < 3*(2*k-1) by omega)).mp h
    omega
  unfold state
  rw [ite_eq_right x,ite_eq_left y]

end Shift
