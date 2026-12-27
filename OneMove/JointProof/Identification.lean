import Pulse
import Restrictions

namespace Ward.Params

variable (w : Params)

/-- Zero-based first heap where the four-move game differs. -/
def hit := if w.r < w.x then (3*w.k-1)*w.P+w.r
  else if w.r = w.x then w.finish-w.x else (3*w.k+2)*w.P

private theorem bucket {j t : Nat} (ht : t < w.P) (hj₀ : j ≤ 3*w.k+1)
    (hs : j < 3*w.k-2 ∨ (w.x ≤ t ∧ (j = 3*w.k-1 → w.r < w.x → w.L ≤ t))) :
    w.row j t = w.normal j t := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  obtain ⟨hL,he,hd⟩ := w.L_spec
  by_cases hj : j < 3*w.k-2
  · simp only [row, normal, hj, ↓reduceIte]
  have ht' := (hs.resolve_left hj).1
  unfold row normal
  simp only [show j ≠ 0 by omega, hj, ↓reduceIte]
  by_cases hj₁ : j < 3*w.k
  · have hm : (j/3)*(2*w.x) + 2*w.x = w.L := by
      rw [← Nat.succ_mul, show (j/3).succ = w.k by omega]
      rfl
    by_cases hj₂ : j = 3*w.k-2
    · rw [ite_eq_left hj₂, ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold A green gap
      repeat' split
      all_goals first | rfl | omega
    have hb := (hs.resolve_left hj).2 (by omega)
    rw [ite_eq_right hj₂, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold B blue gap v u
    repeat' split
    all_goals first | rfl | omega
  have hm : w.L ≤ (j/3)*(2*w.x) := Nat.mul_le_mul_right _ (by omega : w.k ≤ j/3)
  rw [ite_eq_right (by omega : j ≠ 3*w.k-2), ite_eq_right (by omega : j ≠ 3*w.k-1)]
  have hf (i : Nat) : w.fringe i t = w.wave t := by
    unfold fringe gap v
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases hj₂ : j = 3*w.k
  · rw [ite_eq_left hj₂, ite_eq_left (by omega), show (j/3)*(2*w.x) = w.L by
      rw [show j/3 = w.k by omega]; rfl]
    unfold C u red
    rw [hf]
    have h₁ := (w.near_wave w.L t hd).2.1
    repeat' split
    all_goals first | rfl | omega
  rw [ite_eq_right hj₂]
  have hm' : j%3 = 0 → w.P ≤ (j/3)*(2*w.x) := by
    intro hj₃
    have hm₂ := Nat.mul_le_mul_right (2*w.x) (by omega : w.k+1 ≤ j/3)
    rw [Nat.succ_mul] at hm₂
    unfold L at he
    omega
  simp only [D,E,hf,ite_self]
  split
  · rw [red,ite_eq_left (by omega)]
  split
  · rw [green,ite_eq_right (by omega),ite_eq_left (by omega)]
  rw [blue,ite_eq_right (by omega),ite_eq_left (by omega)]

private theorem edge_old {j t : Nat} (hj : j ≤ 3*w.k-3)
    (hl : w.P-w.x ≤ t) :
    w.row j t = if j%3 = 0 then 0 else if j%3 = 1 then 1 else 2 := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have he := w.eq
  have hm : (j/3)*(2*w.x)+2*w.x ≤ w.k*(2*w.x) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hb : j%3 ≠ 0 → (j/3)*(2*w.x)+4*w.x ≤ w.k*(2*w.x) := by
    intro hj'
    rw [show 4*w.x = 2*(2*w.x) by omega, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [row,show j < 3*w.k-2 by omega,↓reduceIte]
  split
  · subst j
    rw [first,ite_eq_right (by omega)]
    decide
  split
  · rw [red,ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  · rw [green,ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold blue
  repeat' rw [ite_eq_right (by omega)]

private theorem edge_new {j t u : Nat} (hj : j+4 ≤ 3*w.k+1)
    (hr : w.r < w.x → j+4 < 3*w.k-1) (hl : w.P-w.x ≤ t) (hu : u < w.x) :
    w.row (j+4) u ≠ w.row j t := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have he := w.L_spec.1
  have hw := w.wave_zero u hu
  rw [w.edge_old (by omega) hl]
  by_cases hs : j+4 < 3*w.k-2
  · have hm := Nat.le_mul_of_pos_left (2*w.x) (by omega : 0 < (j+4)/3)
    simp only [row,show j+4 ≠ 0 by omega,hs,↓reduceIte,red,green,blue,hu,
      show u < (j+4)/3*(2*w.x) by omega,hw,↓reduceIte]
    repeat' split
    all_goals omega
  simp only [row,show j+4 ≠ 0 by omega,hs,↓reduceIte,A,B,C,D,E,fringe,
    show ¬(w.L ≤ u ∧ u < w.L+w.u) by omega,hu,hw,↓reduceIte]
  unfold gap
  repeat' split
  all_goals omega

private theorem cell {n j t : Nat} (ht : t < w.P) (he : n+t+1 = j*w.P+w.P) :
    w.word n = w.row j t := by
  unfold word col
  rw [show n = w.P-1-t+j*w.P by omega, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.zero_add, show w.P-1-(w.P-1-t) = t by omega]

private theorem early_slot {n j t : Nat} (hr : w.r ≠ w.x) (ht : t < w.P)
    (he : n+t+1 = j*w.P+w.P) (hn : n < w.hit) :
    j ≤ 3*w.k+1 ∧ (w.r < w.x → j ≤ 3*w.k-1 ∧ (j = 3*w.k-1 → w.L ≤ t)) := by
  have hk := w.hk
  have hl := w.L_spec.2.1
  unfold hit at hn
  split at hn
  · have hu : j ≤ 3*w.k-1 := by
      apply Nat.le_of_not_lt
      intro h
      have hm := Nat.mul_le_mul_right w.P h
      rw [Nat.succ_mul] at hm
      omega
    refine ⟨by omega,fun _ => ⟨hu,?_⟩⟩
    intro hj
    rw [hj] at he
    omega
  · refine ⟨?_, by omega⟩
    apply Nat.le_of_not_lt
    intro h
    have hm := Nat.mul_le_mul_right w.P (by omega : 3*w.k+2 ≤ j)
    omega

private theorem hit_earlier (hr : w.r ≠ w.x) (n : Nat) (hn : n+w.extra < w.hit) :
    w.word (n+w.extra) ≠ w.word n := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  let j := n/w.P
  let t := w.col n
  have h₁ := Nat.mod_lt n (by omega : 0 < w.P)
  have h₂ := Nat.mod_add_div n w.P
  rw [Nat.mul_comm] at h₂
  have ht : t < w.P := by unfold t col; omega
  have he : n+t+1 = j*w.P+w.P := by unfold t col j; omega
  rw [w.cell ht he]
  by_cases h : t+w.x < w.P
  · have he' : n+w.extra+(t+w.x)+1 = (j+5)*w.P+w.P := by
      unfold extra
      rw [Nat.add_mul]; omega
    obtain ⟨hj,hs⟩ := w.early_slot hr h he' hn
    rw [w.cell h he',w.bucket h hj (Or.inr ⟨by omega,fun h₃ h₄ => (hs h₄).2 h₃⟩),
      w.bucket ht (by omega) (Or.inl (by omega))]
    exact w.front
  let u := t+w.x-w.P
  have hu : u < w.x := by unfold u; omega
  have he' : n+w.extra+u+1 = (j+4)*w.P+w.P := by
    unfold extra u
    rw [Nat.add_mul]; omega
  have hu' : u < w.P := by omega
  obtain ⟨hj,hs⟩ := w.early_slot hr hu' he' hn
  rw [w.cell hu' he']
  apply w.edge_new hj _ (by omega) hu
  intro hlo
  have := w.L_spec.1
  have := hs hlo
  omega

private theorem four_bounds : ∀ d, w.four d → 0 < d ∧ d ≤ w.extra := by
  have hp := w.hp
  have hx := w.hx
  unfold four moves a b c extra
  intros
  omega

private theorem prefix_agree (hw : sg w.moves = w.word) (hr : w.r ≠ w.x)
    (n : Nat) (hn : n < w.hit) : sg w.four n = w.word n := by
  have pos (d : Nat) (hd : w.moves d) : 0 < d := (w.four_bounds d (Or.inl hd)).1
  obtain ⟨ex,cov⟩ := (sg_iff w.moves pos w.word).mp hw
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ok := (sgAux w.four n).2
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro h
      obtain ⟨d,hd,hp,he⟩ := ok.2 _ h
      have bad : w.word (n-d+d) = w.word (n-d) := by
        rw [Nat.sub_add_cancel hp.2, ← he, ih _ (by omega) (by omega)]
      rcases hd with hd|hd
      · exact ex d hd (n-d) bad
      · subst d
        exact w.hit_earlier hr (n-w.extra) (by omega) bad
    · apply Nat.le_of_not_lt
      intro h
      obtain ⟨d,hd,hl,he⟩ := cov n _ h
      have hp := pos d hd
      exact ok.1 ⟨d,Or.inl hd,⟨hp,hl⟩,(ih _ (by omega) (by omega)).trans he⟩

theorem hit_bound : w.extra ≤ w.hit := by
  have hp := w.hp
  have hx := w.hx
  have hk := w.hk
  have h₁ := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k-1)
  have h₂ := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k+5)
  have h₃ := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k+2)
  unfold hit extra finish
  split <;> first | omega | split <;> omega

/-- Before hit the two games agree at every heap. At hit either an
outcome changes, or the isolated 2-to-3 pulse begins. -/
theorem first_difference (hw : sg w.moves = w.word) :
    (∀ n, n < w.hit → sg w.four n = sg w.moves n) ∧
    sg w.four w.hit ≠ sg w.moves w.hit ∧
    (w.r ≠ w.x → sg w.moves w.hit = 0 ∧ sg w.four w.hit ≠ 0) ∧
    (w.r = w.x → sg w.moves w.hit = 2 ∧ sg w.four w.hit = 3) := by
  have hp := w.hp
  have hx := w.hx
  have he := w.hit_bound
  by_cases hr : w.r = w.x
  · have hh : w.hit = w.finish-w.x := by
      rw [hit,ite_eq_right (by omega),ite_eq_left hr]
    have hv := (w.extra_effect hr hw w.hit).1 (by unfold pulse; unfold extra at he; omega)
    refine ⟨?_,by omega,by omega,fun _ => hv⟩
    intro n hn
    exact (w.extra_effect hr hw n).2.1 (by unfold pulse; omega)
  obtain ⟨m,h₀,h₁,h₂⟩ := w.extra_collision hr
  have hm : m+w.extra = w.hit := by
    unfold hit extra
    rw [ite_eq_right hr]
    exact h₂
  have hn : m < w.hit := by unfold extra at hm; omega
  have h₃ : sg w.moves w.hit = 0 := by
    rw [hw,← hm]
    exact h₁
  have hf (d : Nat) (hd : w.four d) : 0 < d := (w.four_bounds d hd).1
  have h₄ := ((sg_iff w.four hf (sg w.four)).mp rfl).1 w.extra (Or.inr rfl) m
  rw [hm,w.prefix_agree hw hr m hn,h₀] at h₄
  exact ⟨fun n hn => (w.prefix_agree hw hr n hn).trans (congrFun hw n).symm,
    by omega,fun _ => ⟨h₃,h₄⟩,by omega⟩

/-- Agreement of the given observations at heaps 0 through N−1 forces
global SG agreement for every positive competitor bounded by the fourth move. -/
def identifies (R : Nat → Nat → Prop) (N : Nat) : Prop :=
  ∀ S : Nat → Prop, (∀ d, S d → 0 < d) → (∀ d, S d → d ≤ w.extra) →
    (∀ n, n < N → R (sg S n) (sg w.moves n)) → sg S = sg w.moves

private theorem identify_at (hw : sg w.moves = w.word) (R : Nat → Nat → Prop)
    (hz : ∀ i j, R i j → (i = 0 ↔ j = 0)) (N : Nat)
    (hn : w.hit < N) (hd : ¬ R (sg w.four w.hit) (sg w.moves w.hit)) :
    w.identifies R N := by
  intro S pos small agree
  have hm : ∀ n, n < w.extra → (sg S n = 0 ↔ w.word n = 0) := by
    intro n h
    rw [← hw]
    exact hz _ _ (agree n (Nat.lt_trans (Nat.lt_of_lt_of_le h w.hit_bound) hn))
  rcases w.prefix_forces S pos small hm with h|h
  · exact congrArg sg h
  · have he : S = w.four := h
    rw [he] at agree
    exact (hd (agree w.hit hn)).elim

private theorem too_short (hw : sg w.moves = w.word) (R : Nat → Nat → Prop)
    (N : Nat) (hm : w.identifies R N) :
    ¬ (∀ n, n < N → R (sg w.four n) (sg w.moves n)) := by
  intro h
  have he := hm w.four (fun d hd => (w.four_bounds d hd).1)
    (fun d hd => (w.four_bounds d hd).2) h
  exact (w.first_difference hw).2.1 (congrFun he _)

/-- Sharp sample counts for recovering the whole SG sequence from either
SG samples or just outcomes. There is no finite outcome test when r=x. -/
theorem identification (hw : sg w.moves = w.word) (N : Nat) :
    (w.identifies Eq N ↔ w.hit < N) ∧
    (w.identifies (fun i j => (i = 0 ↔ j = 0)) N ↔ w.r ≠ w.x ∧ w.hit < N) := by
  obtain ⟨early,bad,sep,_⟩ := w.first_difference hw
  constructor
  · constructor
    · intro h
      apply Nat.lt_of_not_le
      intro h₁
      exact w.too_short hw _ N h (fun n hn => early n (by omega))
    · intro h
      exact w.identify_at hw Eq (by rintro _ _ rfl; exact Iff.rfl) N h bad
  · constructor
    · intro h
      constructor
      · intro hr
        exact w.too_short hw _ N h (fun n _ => (w.extra_effect hr hw n).2.2)
      · apply Nat.lt_of_not_le
        intro h₁
        apply w.too_short hw _ N h
        intro n hn
        rw [early n (by omega)]
    · rintro ⟨hr,hn⟩
      apply w.identify_at hw _ (fun _ _ h => h) N hn
      intro h
      exact (sep hr).2 (h.mpr (sep hr).1)

end Ward.Params
