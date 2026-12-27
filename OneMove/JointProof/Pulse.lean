import Wave
import Nim

namespace Ward.Params

variable (w : Params)

/-- The fourth move and the right endpoint, excluded, of the changed interval. -/
def extra := 5*w.P - w.x
def four (d : Nat) := w.moves d ∨ d = w.extra
def finish := (3*w.k+5)*w.P
abbrev pulse (n : Nat) := w.finish-w.x ≤ n ∧ n < w.finish
def perturbed (n : Nat) := if w.pulse n then 3 else w.word n

private theorem sizes (h : w.r = w.x) :
    0 < w.x ∧ 4*w.x < w.P ∧ 2 ≤ w.k ∧ w.P = w.L + w.x ∧
    w.gap = 0 ∧ w.v = 0 ∧ w.u = w.x := by
  exact ⟨w.hx,w.hp,w.hk,by rw [w.eq,h]; rfl,by simp [gap,h],by simp [v,h],by simp [u,h]⟩

private theorem bin (t : Nat) : w.wave t ≤ 1 := by
  unfold wave; split <;> omega

private theorem front_red {m t : Nat} (hd : 2*w.x ∣ m) :
    w.blue (m+2*w.x) (t+w.x) ≠ w.red m t := by
  have hx := w.hx
  have hf := w.wave_flip t
  have h := (w.near_wave m t hd).2.1
  unfold red blue
  repeat' split
  all_goals omega

private theorem front_green {m t : Nat} (hd : 2*w.x ∣ m) :
    w.red (m+4*w.x) (t+w.x) ≠ w.green m t := by
  have hx := w.hx
  have hf := w.wave_flip t
  have h := (w.near_wave (m+2*w.x) t (Nat.dvd_add hd (Nat.dvd_refl _))).1
  unfold green red
  repeat' split
  all_goals omega

private theorem front_blue {m t : Nat} (hd : 2*w.x ∣ m) :
    w.green (m+4*w.x) (t+w.x) ≠ w.blue m t := by
  have hx := w.hx
  have hf := w.wave_flip t
  have h := (w.near_wave (m+2*w.x) t (Nat.dvd_add hd (Nat.dvd_refl _))).1
  unfold green blue
  repeat' split
  all_goals omega

/-- Continue the three early row formulas beyond their usual cutoff. At r=x
this extension still agrees with every row outside the first x columns. -/
def normal (j t : Nat) :=
  if j = 0 then w.first t else
    let m := (j/3)*(2*w.x)
    if j%3 = 0 then w.red m t else if j%3 = 1 then w.green m t else w.blue m t

theorem front {j t : Nat} :
    normal w (j+5) (t+w.x) ≠ normal w j t := by
  have hx := w.hx
  have hd : 2*w.x ∣ j/3 * (2*w.x) := Nat.dvd_mul_left _ _
  unfold normal
  rw [ite_eq_right (by omega)]
  dsimp only
  by_cases h₀ : j = 0
  · subst j
    have hf := w.wave_flip t
    have ht : w.x ≤ t → t < 2*w.x → w.wave t = 0 := by
      simpa using (w.near_wave 0 t (Nat.dvd_zero _)).2.1
    have hs := w.wave_zero t
    simp only [Nat.zero_add, show 5%3 ≠ 0 by decide, show 5%3 ≠ 1 by decide,
      show 5/3 = 1 by decide, Nat.one_mul, ↓reduceIte]
    unfold first blue
    repeat' split
    all_goals omega
  rw [ite_eq_right h₀]
  by_cases h₁ : j%3 = 0
  · rw [ite_eq_left h₁, ite_eq_right (by omega), ite_eq_right (by omega),
      show (j+5)/3 = j/3+1 by omega, Nat.add_mul, Nat.one_mul]
    exact w.front_red hd
  by_cases h₂ : j%3 = 1
  · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left (by omega),
      show (j+5)/3 = j/3+2 by omega, Nat.add_mul, show 2*(2*w.x) = 4*w.x by omega]
    exact w.front_green hd
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by omega), ite_eq_left (by omega),
    show (j+5)/3 = j/3+2 by omega, Nat.add_mul, show 2*(2*w.x) = 4*w.x by omega]
  exact w.front_blue hd

private theorem normal_eq (h : w.r = w.x) {j t : Nat} (ht : t < w.P)
    (hs : j < 3*w.k-2 ∨ w.x ≤ t) : w.row j t = normal w j t := by
  obtain ⟨hx,hp,hk,hl,hg,hv,hu⟩ := w.sizes h
  by_cases hj : j < 3*w.k-2
  · simp only [row, normal, hj, ↓reduceIte]
  have ht' : w.x ≤ t := by omega
  unfold row normal
  simp only [show j ≠ 0 by omega, hj, ↓reduceIte]
  by_cases hj₁ : j < 3*w.k
  · have hm' : (j/3)*(2*w.x) + 2*w.x = w.L := by
      rw [← Nat.succ_mul, show (j/3).succ = w.k by omega]; rfl
    by_cases hj₂ : j = 3*w.k-2
    · rw [ite_eq_left hj₂, ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold A green
      repeat' split
      all_goals first | rfl | omega
    rw [ite_eq_right hj₂, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold B blue
    repeat' split
    all_goals first | rfl | omega
  have hm' : w.L ≤ (j/3)*(2*w.x) := Nat.mul_le_mul_right _ (by omega : w.k ≤ j/3)
  rw [ite_eq_right (by omega : j ≠ 3*w.k-2), ite_eq_right (by omega : j ≠ 3*w.k-1)]
  by_cases hj₂ : j = 3*w.k
  · rw [ite_eq_left hj₂, ite_eq_left (by omega), show (j/3)*(2*w.x) = w.L by
      rw [show j/3 = w.k by omega]; rfl]
    unfold C fringe red
    repeat' split
    all_goals first | rfl | omega
  rw [ite_eq_right hj₂]
  have hm'' : j%3 = 0 → w.P ≤ (j/3)*(2*w.x) := by
    intro hj₃
    have hm₂ := Nat.mul_le_mul_right (2*w.x) (by omega : w.k+1 ≤ j/3)
    rw [Nat.succ_mul] at hm₂
    unfold L at hl
    omega
  have hh (n : Nat) : w.fringe n t = w.wave t := by
    rw [fringe,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [D,E,hh,ite_self]
  split
  · rw [red,ite_eq_left (by omega)]
  split
  · rw [green,ite_eq_right (by omega),ite_eq_left (by omega)]
  rw [blue,ite_eq_right (by omega),ite_eq_left (by omega)]

private theorem short_col (h : w.r = w.x) {j t : Nat} (hj : 3*w.k-2 ≤ j) (ht : t < w.x) :
    w.row j t = if j = 3*w.k ∨ j = 3*w.k+1 then 3 else 2 := by
  obtain ⟨hx,hp,hk,hl,hg,hv,hu⟩ := w.sizes h
  simp only [row, show j ≠ 0 by omega, show ¬j < 3*w.k-2 by omega, A, B, C, D, E, fringe,
    show ¬ t < w.gap by omega, show t < w.x-w.v by omega, ht,
    show ¬(w.L ≤ t ∧ t < w.L+w.u) by omega, ↓reduceIte]
  repeat' split
  all_goals omega

/-- The new move sends (j,t) to (j+5,t+x) when t < P−x. -/
private theorem inner (h : w.r = w.x) {j t : Nat} (ht : t < w.L) :
    w.row (j+5) (t+w.x) ≠ w.row j t := by
  obtain ⟨hx,hp,hk,hl,hg,hv,hu⟩ := w.sizes h
  by_cases hs : j < 3*w.k-2 ∨ w.x ≤ t
  · rw [w.normal_eq h (by omega : t+w.x < w.P) (.inr (by omega)), w.normal_eq h (by omega) hs]
    exact w.front
  rw [w.short_col h (j:=j) (by omega) (by omega)]
  have he : w.row (j+5) (t+w.x) = w.wave (t+w.x) := by
    unfold row
    repeat' rw [ite_eq_right (by omega)]
    unfold E fringe
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [he]
  have := w.bin (t+w.x)
  split <;> omega

/-- Across the seam the move sends (j,t) to (j+4,t−L). We classify
both ends of each such comparison separately. -/
private theorem seam_source (h : w.r = w.x) {j t : Nat} (ht : t < w.P) (hl : w.L ≤ t) :
    w.row j t = if j = 3*w.k then 2 else if 3*w.k-1 ≤ j then 1
      else if j%3 = 0 then 0 else if j%3 = 1 then 1 else 2 := by
  obtain ⟨hx,hp,hk,hL,hg,hv,hu⟩ := w.sizes h
  have hh := (w.near_wave w.L t w.L_spec.2.2).1 hl (by omega)
  by_cases hs : j < 3*w.k-2
  · have hm : (j/3)*(2*w.x)+2*w.x ≤ w.L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hb : j%3 ≠ 0 → (j/3)*(2*w.x)+4*w.x ≤ w.L := by
      intro hj
      rw [show 4*w.x = 2*(2*w.x) by omega, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [row,hs,↓reduceIte,ite_eq_right (by omega : j ≠ 3*w.k),
      ite_eq_right (by omega : ¬3*w.k-1 ≤ j)]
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
  simp only [row,hs,show j ≠ 0 by omega,↓reduceIte]
  have hf (u : Nat) : w.fringe u t = 1 := by
    rw [fringe,ite_eq_right (by omega),ite_eq_right (by omega),hh]
  simp only [A, B, C, D, E, hf, show ¬t < w.gap by omega, show ¬t < w.x-w.v by omega,
    show ¬t < w.x by omega, show ¬t < w.L by omega, show ¬t < w.L-w.x by omega,
    show ¬t < w.L-w.x+w.u by omega, show t < w.L+w.u by omega, hl, and_self, ↓reduceIte]
  repeat' split
  all_goals omega

private theorem seam_target (h : w.r = w.x) {j t : Nat} (ht : t < w.x) :
    w.row (j+4) t =
      if j+4 < 3*w.k-2 then (if j%3 = 0 then 2 else if j%3 = 1 then 3 else 1)
      else if j = 3*w.k-4 ∨ j = 3*w.k-3 then 3 else 2 := by
  obtain ⟨hx,hp,hk,hL,hg,hv,hu⟩ := w.sizes h
  by_cases hs : j+4 < 3*w.k-2
  · have hm := Nat.le_mul_of_pos_left (2*w.x) (by omega : 0 < (j+4)/3)
    have hw := w.wave_zero t ht
    simp only [row, show j+4 ≠ 0 by omega,hs,↓reduceIte,red,green,blue,ht,
      show t < (j+4)/3*(2*w.x) by omega,hw,↓reduceIte]
    repeat' split
    all_goals omega
  rw [w.short_col h (by omega) ht,ite_eq_right hs]
  split <;> split <;> omega

private theorem position {n j t : Nat} (ht : t < w.P) (hn : n+t+1 = (j+1)*w.P) :
    w.word n = w.row j t ∧ (w.pulse n ↔ j = 3*w.k+4 ∧ t < w.x) := by
  have hp := w.hp
  rw [Nat.succ_mul] at hn
  constructor
  · unfold word col
    rw [show n = w.P-1-t+j*w.P by omega, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.zero_add, show w.P-1-(w.P-1-t) = t by omega]
  · unfold pulse finish
    have hf : (3*w.k+5)*w.P = (3*w.k+4)*w.P+w.P := by rw [Nat.succ_mul]
    rcases Nat.lt_trichotomy j (3*w.k+4) with h|h|h
    · have hh := Nat.mul_le_mul_right w.P h
      rw [Nat.succ_mul] at hh
      omega
    · subst j; omega
    · have hh := Nat.mul_le_mul_right w.P h
      rw [Nat.succ_mul] at hh
      omega

private theorem coords (n : Nat) :
    ∃ j t, t < w.P ∧ n+t+1 = (j+1)*w.P := by
  have hp := w.hp
  have h := Nat.mod_lt n (by omega : 0 < w.P)
  have he := Nat.mod_add_div n w.P
  rw [Nat.mul_comm] at he
  refine ⟨n/w.P,w.col n,?_,?_⟩
  · unfold col; omega
  · rw [Nat.succ_mul]; unfold col; omega

/-- Exactly one strip of equal labels is joined by the new distance. -/
private theorem old_extra (h : w.r = w.x) (n : Nat) :
    w.word (n+w.extra) = w.word n ↔ w.pulse (n+w.extra) := by
  obtain ⟨j,t,ht,hn⟩ := w.coords n
  obtain ⟨hx,hp,hk,hL,hg,hv,hu⟩ := w.sizes h
  rw [(w.position ht hn).1]
  by_cases hl : t < w.L
  · have hh := w.position (n:=n+w.extra) (j:=j+5) (by omega : t+w.x < w.P)
      (by rw [Nat.add_right_comm j 5, Nat.add_mul (j+1)]; unfold extra; omega)
    rw [hh.1,hh.2]
    exact iff_of_false (w.inner h hl) (by omega)
  have hh := w.position (n:=n+w.extra) (j:=j+4) (by omega : t-w.L < w.P)
    (by rw [Nat.add_right_comm j 4, Nat.add_mul (j+1)]; unfold extra; omega)
  rw [hh.1,hh.2,w.seam_target h (by omega),w.seam_source h ht (by omega)]
  repeat' split
  all_goals omega

private theorem old_pulse (h : w.r = w.x) {n : Nat} (hs : w.pulse n) :
    w.word n = 2 := by
  obtain ⟨j,t,ht,hn⟩ := w.coords n
  have hq := (w.position ht hn).2.mp hs
  rw [(w.position ht hn).1,w.short_col h (by omega) hq.2,ite_eq_right (by omega)]

private theorem late {n : Nat} (hn : (3*w.k+2)*w.P ≤ n) : w.word n ≤ 2 := by
  have hp := w.hp
  have hj := (Nat.le_div_iff_mul_le (by omega : 0 < w.P)).mpr hn
  have := w.bin (w.col n)
  unfold word row
  repeat' rw [ite_eq_right (by omega)]
  unfold E fringe
  repeat' split
  all_goals omega

private theorem dist {d : Nat} (hd : w.moves d) : w.x ≤ d ∧ d ≤ 2*w.P+w.x := by
  have hp := w.hp
  unfold moves a b c at hd
  omega

private theorem finish_eq : w.finish = (3*w.k+2)*w.P + 3*w.P := by
  unfold finish
  rw [show 3*w.k+5 = 3*w.k+2+3 by omega,Nat.add_mul (3*w.k+2)]

private theorem separated (h : w.r = w.x)
    (he : ∀ d, w.moves d → ∀ n, w.word (n+d) ≠ w.word n)
    (d : Nat) (hd : w.four d) (n : Nat) : w.perturbed (n+d) ≠ w.perturbed n := by
  have hp := w.hp
  have hx := w.hx
  have hf := w.finish_eq
  have hd' : w.x ≤ d := by
    rcases hd with hd|rfl
    · exact (w.dist hd).1
    unfold extra
    omega
  unfold perturbed
  by_cases hs : w.pulse n
  · rw [ite_eq_left hs,ite_eq_right (by unfold pulse at *; omega)]
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (w.late (by unfold pulse at hs; omega)))
  rw [ite_eq_right hs]
  by_cases ht : w.pulse (n+d)
  · rw [ite_eq_left ht]
    rcases hd with hd|rfl
    · have hd₂ := (w.dist hd).2
      exact Nat.ne_of_gt (Nat.lt_succ_of_le (w.late (by unfold pulse at ht; omega)))
    rw [← (w.old_extra h n).mpr ht,w.old_pulse h ht]
    decide
  rw [ite_eq_right ht]
  rcases hd with hd|rfl
  · exact he d hd n
  exact mt (w.old_extra h n).mp ht

private theorem covered (h : w.r = w.x)
    (hc : ∀ n, Covers w.moves w.word n) (n : Nat) :
    Covers w.four w.perturbed n := by
  intro k hk
  have hp := w.hp
  have hx := w.hx
  have hf := w.finish_eq
  by_cases h₀ : k < w.word n
  · obtain ⟨d,hd,hn,he⟩ := hc n k h₀
    refine ⟨d,Or.inl hd,hn,?_⟩
    have hs : ¬w.pulse (n-d) := by
      intro hs
      have hk' := w.old_pulse h hs
      have hn' : w.word n ≤ 2 := w.late (by unfold pulse at hs; omega)
      omega
    rw [perturbed,ite_eq_right hs,he]
  unfold perturbed at hk
  split at hk
  · rename_i hs
    have h₂ := w.old_pulse h hs
    have he : w.extra ≤ n ∧ ¬w.pulse (n-w.extra) := by
      have hh := w.hk
      have h₁ := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k+2)
      unfold extra pulse at *
      omega
    refine ⟨w.extra,Or.inr rfl,he.1,?_⟩
    have hh := w.old_extra h (n-w.extra)
    rw [Nat.sub_add_cancel he.1] at hh
    rw [perturbed,ite_eq_right he.2,← hh.mpr hs]
    omega
  · omega

/-- For the odd multiples P=(2k+1)x the fourth move replaces a single
interval of twos by threes, with no change anywhere else. -/
theorem four_sg (h : w.r = w.x) (hw : sg w.moves = w.word) :
    sg w.four = w.perturbed := by
  have hx := w.hx
  have hp := w.hp
  have pos : ∀ d, w.moves d → 0 < d := by
    intro d hd
    have := w.dist hd
    omega
  have pos' : ∀ d, w.four d → 0 < d := by
    rintro d (hd|rfl)
    · exact pos d hd
    unfold extra
    omega
  obtain ⟨he,hc⟩ := (sg_iff _ pos _).mp hw
  exact (sg_iff _ pos' _).mpr ⟨w.separated h he, w.covered h hc⟩

theorem extra_effect (h : w.r = w.x) (hw : sg w.moves = w.word) (n : Nat) :
    (w.pulse n → sg w.moves n = 2 ∧ sg w.four n = 3) ∧
    (¬w.pulse n → sg w.four n = sg w.moves n) ∧
    (sg w.four n = 0 ↔ sg w.moves n = 0) := by
  rw [w.four_sg h hw, hw, perturbed]
  by_cases hs : w.pulse n
  · rw [ite_eq_left hs, w.old_pulse h hs]
    omega
  rw [ite_eq_right hs]
  omega

theorem finish_delay (h : w.r = w.x) : w.finish = w.qG + 3*w.P := by
  have hx := w.hx
  rw [w.finish_eq, qG, ite_eq_right (by omega), show w.x-w.r = 0 by omega, Nat.sub_zero]

/-- The last changed heap is followed only by labels at most two, so
no positive period of the four-move game can start at or before it. -/
theorem extra_period_iff (h : w.r = w.x) (hw : sg w.moves = w.word) (s d : Nat) :
    (0 < d ∧ ∀ n, s ≤ n → sg w.four (n+d) = sg w.four n) ↔
    (w.finish ≤ s ∧ (0 < d ∧ ∀ n, s ≤ n → sg w.moves (n+d) = sg w.moves n)) := by
  have hx := w.hx
  have hp := w.hp
  have hf := w.finish_eq
  have agree (n : Nat) (hn : w.finish ≤ n) : sg w.four n = sg w.moves n :=
    (w.extra_effect h hw n).2.1 (by unfold pulse; omega)
  constructor
  · rintro ⟨hd,hs⟩
    have ht : w.finish ≤ s := by
      apply Classical.byContradiction
      intro hns
      have he := hs (w.finish-1) (by omega)
      rw [agree _ (by omega), ((w.extra_effect h hw _).1 (by unfold pulse; omega)).2,hw] at he
      have := w.late (by omega : (3*w.k+2)*w.P ≤ w.finish-1+d)
      omega
    refine ⟨ht,hd,?_⟩
    intro n hn
    rw [← agree _ (by omega), ← agree _ (by omega),hs n hn]
  · rintro ⟨ht,hd,hs⟩
    refine ⟨hd,?_⟩
    intro n hn
    rw [agree _ (by omega), agree _ (by omega),hs n hn]

end Ward.Params


