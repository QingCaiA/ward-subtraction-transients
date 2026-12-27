import Step
import Nim

namespace Ward.Params

variable (w : Params)

private def optionAt (n d : Nat) := if d ≤ n then w.word (n-d) else 9

/-- Column indices run backwards. The last heap of row j has index P*j+P-1. -/
private theorem cell_eq {n j t : Nat} (ht : t < w.P)
    (h : n+t+1 = w.P*j+w.P) : w.word n = w.row j t := by
  have hd : n/w.P = j := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
      omega
  unfold word col
  rw [Nat.mod_eq_sub_mul_div,hd,show w.P-1-(n-w.P*j) = t by omega]

/-- Subtracting d adds d to the reversed column. Quotient l records how
many rows to go back, including the case when this overshoots heap zero. -/
private theorem carry {n j t d l u : Nat}
    (h : n+t+1 = w.P*j+w.P) (hu : u < w.P) (he : t+d = w.P*l+u) :
    w.optionAt n d = w.past j l u := by
  unfold past optionAt
  by_cases hl : j < l
  · have hh := Nat.mul_le_mul_left w.P (show j+1 ≤ l from hl)
    rw [Nat.mul_add,Nat.mul_one] at hh
    rw [ite_eq_right (by omega),ite_eq_left hl]
    rfl
  · have hh := Nat.mul_le_mul_left w.P (show l ≤ j by omega)
    rw [ite_eq_left (by omega),ite_eq_right hl]
    apply w.cell_eq hu
    rw [Nat.mul_sub]
    omega

private theorem local_rule
    (h : ∀ j : Nat, w.step (w.past j 3) (w.past j 2) (w.past j 1) (w.row j))
    (n : Nat) :
    isNext (w.word n) (w.optionAt n w.a) (w.optionAt n w.b) (w.optionAt n w.c) := by
  have hp := w.hp
  have hx := w.hx
  let j := n/w.P
  let t := w.col n
  have hm := Nat.mod_lt n (by omega : 0 < w.P)
  have ht : t < w.P := by unfold t col; omega
  have hn : n+t+1 = w.P*j+w.P := by
    have := Nat.div_add_mod n w.P
    unfold t col j
    omega
  rw [w.cell_eq ht hn]
  by_cases h₁ : t < w.x
  · have ha := w.carry (d := w.a) (l := 0) (u := t+w.P-w.x) hn
      (by omega) (by unfold a; omega)
    have hb := w.carry (d := w.b) (l := 1) (u := t+w.P-w.x) hn
      (by omega) (by unfold b; omega)
    have hc := w.carry (d := w.c) (l := 2) (u := t+w.x) hn
      (by omega) (by unfold c; omega)
    rw [ha,hb,hc,show w.past j 0 = w.row j by simp [past]]
    exact (h j).1 t h₁
  have ha := w.carry (d := w.a) (l := 1) (u := t-w.x) hn
    (by omega) (by unfold a; omega)
  have hb := w.carry (d := w.b) (l := 2) (u := t-w.x) hn
    (by omega) (by unfold b; omega)
  rw [ha,hb]
  by_cases h₂ : t < w.P-w.x
  · have hc := w.carry (d := w.c) (l := 2) (u := t+w.x) hn
      (by omega) (by unfold c; omega)
    rw [hc]
    exact (h j).2.1 t (by omega) h₂
  · have hc := w.carry (d := w.c) (l := 3) (u := t+w.x-w.P) hn
      (by omega) (by unfold c; omega)
    rw [hc]
    exact (h j).2.2 t (by omega) ht

private theorem mex_bound {m a b c : Nat} (h : isNext m a b c) : m ≤ 3 := by
  by_cases hm : m ≤ 3
  · exact hm
  have h₀ := h.2.2.2 0 (by omega)
  have h₁ := h.2.2.2 1 (by omega)
  have h₂ := h.2.2.2 2 (by omega)
  have h₃ := h.2.2.2 3 (by omega)
  omega

/-- A row-by-row certificate implies the recursive SG equations on every heap.
The sentinel 9 cannot witness a value below a mex of at most three. -/
theorem transfer (h : ∀ j : Nat,
    w.step (w.past j 3) (w.past j 2) (w.past j 1) (w.row j)) :
    sg w.moves = w.word := by
  have hx := w.hx
  have hp := w.hp
  have pos : ∀ d, w.moves d → 0 < d := by
    unfold moves a b c
    intros
    omega
  apply (sg_iff w.moves pos w.word).mpr
  constructor
  · intro d hd n
    have he : w.optionAt (n+d) d = w.word n := by
      rw [optionAt,ite_eq_left (by omega),Nat.add_sub_cancel]
    have hn := w.local_rule h (n+d)
    rw [← he]
    rcases hd with rfl|rfl|rfl
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2.1
  · intro n k hk
    have hn := w.local_rule h n
    have hm := mex_bound hn
    have realMove (d : Nat) (hd : w.moves d) (he : k = w.optionAt n d) :
        ∃ e, w.moves e ∧ e ≤ n ∧ w.word (n-e) = k := by
      unfold optionAt at he
      split at he
      · exact ⟨d,hd,by assumption,he.symm⟩
      · omega
    rcases hn.2.2.2 k hk with ha|hb|hc
    · exact realMove w.a (Or.inl rfl) ha
    · exact realMove w.b (Or.inr (Or.inl rfl)) hb
    · exact realMove w.c (Or.inr (Or.inr rfl)) hc

end Ward.Params
