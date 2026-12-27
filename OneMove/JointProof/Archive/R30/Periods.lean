import Formula
import Onset
import Arithmetic
import Primitive

namespace Ward.Params

variable (w : Params)

private theorem col_shift (n d : Nat) : (w.col (n+d)+d)%w.P = w.col n := by
  have hp := w.hp
  have hn := Nat.mod_lt n (by omega : 0 < w.P)
  have hd := Nat.mod_lt d (by omega : 0 < w.P)
  unfold col
  rw [← Nat.add_mod_mod, Nat.add_mod n d]
  by_cases h : n%w.P + d%w.P < w.P
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.P ≤ n%w.P+d%w.P),
        Nat.mod_eq_of_lt (by omega : n%w.P+d%w.P-w.P < w.P),
        Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem zero_cycle (i : Nat) : w.E i = 0 ↔ w.x ≤ i%(2*w.x) := by
  have hx := w.hx
  by_cases hi : i < w.x
  · rw [Nat.mod_eq_of_lt (by omega : i < 2*w.x)]
    unfold E fringe
    rw [w.wave_zero i hi]
    split <;> (try split) <;> omega
  unfold E fringe gap wave
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split <;> omega

theorem tail_shift (n d : Nat) (hd : w.period ∣ d) : w.tail (n+d) = w.tail n := by
  have e := w.col_shift n d
  have hp := w.hp
  have hc : w.col (n+d) < w.P := by unfold col; omega
  unfold tail
  by_cases hr : w.r = 0
  · rw [period,ite_eq_left hr] at hd
    have ht (i : Nat) : w.E i = w.wave i := by
      by_cases hi : i < w.x
      · simp [E, fringe, gap, hr, hi, w.wave_zero _ hi]
      · unfold E fringe gap v
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ht,ht,← e]
    unfold wave
    rw [Nat.mod_mod_of_dvd _ (w.collapse_iff.mpr hr), Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  · rw [period,ite_eq_right hr] at hd
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,
        Nat.mod_eq_of_lt hc] at e
    rw [e]

private theorem necessary (s d : Nat)
    (h : ∀ n, s ≤ n → (w.word (n+d) = 0 ↔ w.word n = 0)) :
    w.period ∣ d := by
  have hp := w.hp
  simp only [period, ← w.collapse_iff]
  apply primitive w.hx hp
  intro i hi
  let m := (w.P-1-i) + w.P*(s+w.qO+d)
  have hm : s + w.qO + d ≤ m := by
    have := Nat.le_mul_of_pos_left (s+w.qO+d) (by omega : 0 < w.P)
    unfold m
    omega
  have hc : w.col m = i := by
    unfold m col
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega
  have he := w.col_shift (m-d) d
  have hw := h (m-d) (by omega)
  rw [Nat.sub_add_cancel (by omega : d ≤ m)] at he hw
  rw [hc] at he
  rw [← w.zero_cycle, ← w.zero_cycle, he, ← hc]
  exact (w.onsetO.1 (m-d) (by omega)).symm.trans (hw.symm.trans (w.onsetO.1 m (by omega)))

theorem outcome_period_iff (s d : Nat) :
    (0 < d ∧ ∀ n, s ≤ n → (sg w.moves (n+d) = 0 ↔ sg w.moves n = 0)) ↔
    0 < d ∧ w.qO ≤ s ∧ w.period ∣ d := by
  rw [w.formula]
  constructor
  · rintro ⟨hd,h⟩
    have hm := w.necessary s d h
    refine ⟨hd,?_,hm⟩
    apply Nat.le_of_not_lt
    intro hs
    have he := w.onsetO.1 (w.qO-1+d) (by omega)
    rw [w.tail_shift _ _ hm] at he
    exact w.onsetO.2 ((h _ (by omega : s ≤ w.qO-1)).symm.trans he)
  · rintro ⟨hd,hq,hm⟩
    refine ⟨hd,fun n hn => ?_⟩
    rw [w.onsetO.1 _ (by omega),w.onsetO.1 n (by omega),w.tail_shift _ _ hm]

theorem grundy_period_iff (s d : Nat) :
    (0 < d ∧ ∀ n, s ≤ n → sg w.moves (n+d) = sg w.moves n) ↔
    0 < d ∧ w.qG ≤ s ∧ w.period ∣ d := by
  rw [w.formula]
  constructor
  · rintro ⟨hd,h⟩
    have hm := w.necessary s d (fun n hn => by rw [h n hn])
    refine ⟨hd,?_,hm⟩
    apply Nat.le_of_not_lt
    intro hs
    have he := w.onsetG.1 (w.qG-1+d) (by omega)
    rw [w.tail_shift _ _ hm] at he
    exact w.onsetG.2 ((h _ (by omega : s ≤ w.qG-1)).symm.trans he)
  · rintro ⟨hd,hq,hm⟩
    refine ⟨hd,fun n hn => ?_⟩
    rw [w.onsetG.1 _ (by omega),w.onsetG.1 n (by omega),w.tail_shift _ _ hm]

end Ward.Params
