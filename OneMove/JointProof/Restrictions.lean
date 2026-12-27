import Wave
import Arithmetic
import Nim

namespace Ward.Params

variable (w : Params)

private theorem reverse_read (j t n : Nat) (ht : t < w.P)
    (he : n+t+1 = j*w.P+w.P) : w.word n = w.row j t := by
  have hd : n/w.P = j := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]
      omega
  unfold word col
  rw [Nat.mod_eq_sub_mul_div,hd,Nat.mul_comm w.P j,show w.P-1-(n-j*w.P) = t by omega]

private theorem zero_first (n : Nat) (hn : n < w.a) : w.word n = 0 := by
  have hx := w.hx
  unfold a at hn
  rw [w.reverse_read 0 (w.P-1-n) n (by omega) (by omega)]
  unfold row
  rw [ite_eq_left rfl,first,ite_eq_right (by omega)]

private theorem zero_wave (t : Nat) (ht : w.x ≤ t) (hu : t < 2*w.x) :
    w.wave t = 0 := by
  unfold wave
  rw [Nat.mod_eq_of_lt hu,ite_eq_right (by omega)]

private theorem zero_second (n : Nat) (hn : 2*w.a ≤ n) (hb : n < w.b) :
    w.word n = 0 := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  unfold a at hn
  unfold b at hb
  let t := 2*w.P-1-n
  have ht : w.x ≤ t ∧ t < 2*w.x := by unfold t; omega
  rw [w.reverse_read 1 t n (by omega) (by unfold t; omega)]
  unfold row
  rw [ite_eq_right (by decide),ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_right (by decide),ite_eq_left (by decide)]
  unfold green
  rw [ite_eq_right (by omega),ite_eq_left (by omega),w.zero_wave t ht.1 ht.2]

private theorem zero_third_start : w.word (3*w.P) = 0 := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  rw [w.reverse_read 3 (w.P-1) _ (by omega) (by omega)]
  unfold row
  rw [ite_eq_right (by decide),ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_left (by decide)]
  unfold red
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem zero_strip (j t : Nat) (hj : 3 ≤ j) (hl : w.x ≤ t) (hu : t < 2*w.x) :
    w.row j t = 0 := by
  have hx := w.hx
  have hm := Nat.mul_le_mul_right (2*w.x) (by omega : 1 ≤ j/3)
  have hL := w.L_spec.1
  have he := w.zero_wave t hl hu
  unfold row
  rw [ite_eq_right (by omega)]
  split
  · dsimp only
    unfold red green blue
    grind (splits := 40) -ring only
  · unfold A B C D E fringe gap v
    grind (splits := 40) -ring only

private theorem zero_far (j : Nat) (hj : 4 ≤ j) (hn : j ≠ 5) :
    w.row j (3*w.x) = 0 := by
  have hx := w.hx
  have hk := w.hk
  have hm := Nat.mul_le_mul_right (2*w.x) (by omega : 1 ≤ j/3)
  have h₁ (h : 6 ≤ j) : 4*w.x ≤ (j/3)*(2*w.x) := by
    have := Nat.mul_le_mul_right (2*w.x) (by omega : 2 ≤ j/3)
    omega
  have hL := w.L_spec.1
  have h₂ (h : j = 3*w.k-1) : 6*w.x ≤ w.L := by
    have := Nat.mul_le_mul_right (2*w.x) (by omega : 3 ≤ w.k)
    unfold L
    omega
  have he : w.wave (3*w.x) = 0 := by
    rw [show 3*w.x = w.x + 2*w.x by omega]
    unfold wave
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : w.x < 2*w.x),ite_eq_right (by omega)]
  unfold row
  rw [ite_eq_right (by omega)]
  split
  · dsimp only
    by_cases h : 6 ≤ j
    · have := h₁ h
      unfold red green blue
      grind (splits := 30) -ring only
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      unfold green
      rw [ite_eq_right (by omega),ite_eq_left (by omega),he]
  · by_cases h : j = 3*w.k-1
    · have := h₂ h
      rw [ite_eq_right (by omega),ite_eq_left h]
      unfold B gap v
      grind (splits := 30) -ring only
    · rw [ite_eq_right h]
      unfold A C D E fringe gap v
      grind (splits := 30) -ring only

/-- Gaps between these sampled zeros are too short to hide the initial
zero block, except for a, the interval [b,c], and the single distance 5P−x. -/
private theorem small_filter (d : Nat) (small : d ≤ 5*w.P-w.x)
    (h : ∀ n, n+d < 5*w.P-w.x → w.word n = 0 → w.word (n+d) ≠ 0) :
    d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c) ∨ d = 5*w.P-w.x := by
  have hp := w.hp
  have hx := w.hx
  have ha : w.a = w.P - w.x := rfl
  have hb : w.b = 2*w.P - w.x := rfl
  have hc : w.c = 2*w.P + w.x := rfl
  have keep (n : Nat) (hupp : n < 5*w.P-w.x) (hn : w.word n = 0) : n < d ∨ d+w.a ≤ n := by
    by_cases hd : n < d
    · exact Or.inl hd
    right
    apply Nat.le_of_not_lt
    intro hu
    have hh := h (n-d) (by omega) (w.zero_first _ (by omega))
    rw [Nat.sub_add_cancel (by omega : d ≤ n)] at hh
    exact hh hn
  have cell (j : Nat) (smallj : j ≤ 4) (t : Nat) (ht : w.x ≤ t ∧ t < w.P) (hz : w.row j t = 0) :
      j*w.P+w.P-1-t < d ∨ d+w.a ≤ j*w.P+w.P-1-t := by
    apply keep
    · have := Nat.mul_le_mul_right w.P smallj
      omega
    rw [w.reverse_read j t _ ht.2 (by omega),hz]
  have h₀ : w.a ≤ d := by
    apply Nat.le_of_not_lt
    intro hd
    have hh := h 0 (by omega) (w.zero_first _ (by omega))
    rw [Nat.zero_add] at hh
    exact hh (w.zero_first _ hd)
  have h₁ := keep _ (by omega) (w.zero_second (2*w.a) (Nat.le_refl _) (by omega))
  have h₂ := keep _ (by omega) (w.zero_second (w.b-1) (by omega) (by omega))
  have h₃ := keep _ (by omega) w.zero_third_start
  have h₄ := cell 3 (by decide) w.x (by omega) (w.zero_strip _ _ (by decide) (by omega) (by omega))
  have h₅ := cell 4 (by decide) (3*w.x) (by omega) (w.zero_far _ (by decide) (by decide))
  have h₆ := cell 4 (by decide) w.x (by omega) (w.zero_strip _ _ (by decide) (by omega) (by omega))
  omega

private theorem large_filter (d : Nat) (small : ¬ d ≤ 5*w.P-w.x)
    (h : ∀ n, w.word n = 0 → w.word (n+d) ≠ 0) :
    False := by
  have hp := w.hp
  have hx := w.hx
  have ha : w.a = w.P - w.x := rfl
  have keep (n : Nat) (hn : w.word n = 0) : n < d ∨ d+w.a ≤ n := by
    by_cases hd : n < d
    · exact Or.inl hd
    right
    apply Nat.le_of_not_lt
    intro hu
    have hh := h (n-d) (w.zero_first _ (by omega))
    rw [Nat.sub_add_cancel (by omega : d ≤ n)] at hh
    exact hh hn
  have cell (j t : Nat) (ht : t < w.P) (hz : w.row j t = 0) :
      j*w.P+w.P-1-t < d ∨ d+w.a ≤ j*w.P+w.P-1-t := by
    apply keep
    rw [w.reverse_read j t _ ht (by omega),hz]
  have h₇ := cell 5 (2*w.x-1) (by omega) (w.zero_strip _ _ (by decide) (by omega) (by omega))
  have h₈ := cell 5 w.x (by omega) (w.zero_strip _ _ (by decide) (by omega) (by omega))
  have base : 5*w.P+w.P-1-w.x < d := by omega
  clear h₇ h₈
  have more (j : Nat) (hj : 5 ≤ j) : j*w.P+w.P-1-w.x < d := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj' : 5 ≤ j
      · have lo := ih hj'
        have left := cell (j+1) (3*w.x) (by omega) (w.zero_far _ (by omega) (by omega))
        have right := cell (j+1) w.x (by omega) (w.zero_strip _ _ (by omega) (by omega) (by omega))
        rw [Nat.add_mul,Nat.one_mul] at left right ⊢
        omega
      · rw [show j = 4 by omega]
        omega
  have up := more d (by omega)
  have := Nat.mul_le_mul_left d (by omega : 1 ≤ w.P)
  omega

private theorem remove_interior (d : Nat) (h₁ : w.b < d) (h₂ : d < w.c)
    (h : ∀ n, n+d < 5*w.P-w.x → w.word n = 0 → w.word (n+d) ≠ 0) : False := by
  have hx := w.hx
  have hp := w.hp
  have ha : w.a = w.P-w.x := rfl
  unfold b at h₁
  unfold c at h₂
  let n := max (2*w.a) (4*w.P-2*w.x-d)
  have hn : 2*w.a ≤ n ∧ n < w.b ∧ 4*w.P-2*w.x ≤ n+d ∧ n+d < 4*w.P-w.x := by
    unfold n b
    omega
  apply h n (by omega) (w.zero_second _ hn.1 hn.2.1)
  rw [w.reverse_read 3 (4*w.P-1-(n+d)) _ (by omega) (by omega)]
  exact w.zero_strip _ _ (by decide) (by omega) (by omega)

/-- The last possible extra distance is blocked by two explicit zeros
unless the Euclidean remainder is exactly half a wavelength. -/
theorem extra_collision (hrx : w.r ≠ w.x) :
    ∃ n, w.word n = 0 ∧ w.word (n+(5*w.P-w.x)) = 0 ∧
      n+(5*w.P-w.x) = if w.r < w.x then (3*w.k-1)*w.P+w.r else (3*w.k+2)*w.P := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  obtain ⟨hl,he,hd⟩ := w.L_spec
  by_cases hs : w.r < w.x
  · let j := 3*w.k-6
    let n := j*w.P+w.x+w.r
    have hz : w.word n = 0 := by
      rw [w.reverse_read j (w.L-w.x-1) _ (by omega) (by unfold n; omega)]
      unfold row
      split
      · unfold first
        rw [ite_eq_right (by omega)]
      · have hm : j/3*(2*w.x) = w.L - 4*w.x := by
          rw [show j/3 = w.k-2 by unfold j; omega,Nat.sub_mul]
          unfold L
          omega
        rw [ite_eq_left (by unfold j; omega)]
        dsimp only
        rw [ite_eq_left (by unfold j; omega),hm]
        unfold red
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have hj : j+5 = 3*w.k-1 := by unfold j; omega
    refine ⟨n,hz,?_,?_⟩
    case refine_2 =>
      rw [ite_eq_left hs, ← hj,Nat.add_mul]
      unfold n; omega
    rw [w.reverse_read (j+5) (w.L-1) _ (by omega) (by unfold n; rw [Nat.add_mul]; omega)]
    unfold row
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hj]
    unfold B gap v u
    rw [Nat.min_eq_right (by omega : w.r ≤ w.x),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
  let j := 3*w.k-3
  let n := j*w.P+w.x
  have hz : w.word n = 0 := by
    rw [w.reverse_read j (w.P-w.x-1) _ (by omega) (by unfold n; omega)]
    unfold row
    rw [ite_eq_right (by unfold j; omega),ite_eq_left (by unfold j; omega)]
    dsimp only
    have hm : j/3*(2*w.x) = w.L - 2*w.x := by
      rw [show j/3 = w.k-1 by unfold j; omega,Nat.sub_mul]
      unfold L
      omega
    rw [ite_eq_left (by unfold j; omega),hm]
    unfold red
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have hj : j+5 = 3*w.k+2 := by unfold j; omega
  refine ⟨n,hz,?_,?_⟩
  case refine_2 =>
    rw [ite_eq_right hs, ← hj,Nat.add_mul]
    unfold n; omega
  rw [w.reverse_read (j+5) (w.P-1) _ (by omega) (by unfold n; rw [Nat.add_mul]; omega)]
  unfold row
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold E fringe gap v
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact (w.near_wave w.L (w.P-1) hd).2.1 (by omega) (by omega)

private theorem early_moves (d : Nat) (small : d ≤ 5*w.P-w.x)
    (h : ∀ n, n+d < 5*w.P-w.x → w.word n = 0 → w.word (n+d) ≠ 0) :
    w.moves d ∨ d = 5*w.P-w.x := by
  rcases w.small_filter d small h with ha | hbc | he
  · exact Or.inl (Or.inl ha)
  · by_cases hb : d = w.b
    · exact Or.inl (Or.inr (Or.inl hb))
    by_cases hc : d = w.c
    · exact Or.inl (Or.inr (Or.inr hc))
    exact (w.remove_interior d (by omega) (by omega) h).elim
  · exact Or.inr he

/-- Any distance avoiding pairs of zeros must be an original move or
the exceptional fourth move. This includes arbitrary large distances. -/
theorem zero_restriction (d : Nat) (h : ∀ n, w.word n = 0 → w.word (n+d) ≠ 0) :
    w.moves d ∨ (w.r = w.x ∧ d = 5*w.P-w.x) := by
  by_cases small : d ≤ 5*w.P-w.x
  · rcases w.early_moves d small (fun n _ => h n) with hm|he
    · exact Or.inl hm
    · subst d
      refine Or.inr ⟨?_,rfl⟩
      apply Classical.byContradiction
      intro hr
      obtain ⟨n,hz,he,_⟩ := w.extra_collision hr
      exact h n hz he
  · exact (w.large_filter d small h).elim

private theorem nonzero_first (n : Nat) (hl : w.a ≤ n) (hu : n < 2*w.a) :
    w.word n ≠ 0 := by
  have hp := w.hp
  have hx := w.hx
  have hk := w.hk
  unfold a at hl hu
  by_cases hn : n < w.P
  · rw [w.reverse_read 0 (w.P-1-n) _ (by omega) (by omega)]
    unfold row
    rw [ite_eq_left rfl, first, ite_eq_left (by omega)]
    decide
  · rw [w.reverse_read 1 (2*w.P-1-n) _ (by omega) (by omega)]
    unfold row
    rw [ite_eq_right (by decide),ite_eq_left (by omega)]
    dsimp only
    rw [ite_eq_right (by decide),ite_eq_left (by decide)]
    unfold green
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    decide

private theorem nonzero_second (n : Nat) (hl : w.b ≤ n) (hu : n < 3*w.P) :
    w.word n ≠ 0 := by
  have hp := w.hp
  have hx := w.hx
  have hk := w.hk
  unfold b at hl
  by_cases hn : n < 2*w.P
  · rw [w.reverse_read 1 (2*w.P-1-n) _ (by omega) (by omega)]
    unfold row
    rw [ite_eq_right (by decide),ite_eq_left (by omega)]
    dsimp only
    rw [ite_eq_right (by decide),ite_eq_left (by decide)]
    unfold green
    rw [ite_eq_left (by omega)]
    decide
  · rw [w.reverse_read 2 (3*w.P-1-n) _ (by omega) (by omega)]
    unfold row
    rw [ite_eq_right (by decide),ite_eq_left (by omega)]
    dsimp only
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    unfold blue
    split
    · decide
    rw [ite_eq_right (by omega)]
    split
    · decide
    split <;> decide

/-- Outcome agreement forces the original moves at heaps a, b and a+c−1.
There remains at most one choice of an additional move. -/
private theorem forced (S : Nat → Prop) (pos : ∀ d, S d → 0 < d)
    (ho : ∀ n, n < 5*w.P-w.x → (sg S n = 0 ↔ w.word n = 0))
    (onlyMoves : ∀ d, S d → w.moves d ∨ d = 5*w.P-w.x) :
    S = w.moves ∨ S = fun d => w.moves d ∨ d = 5*w.P-w.x := by
  have hp := w.hp
  have hx := w.hx
  have ha : w.a = w.P-w.x := rfl
  have hb : w.b = 2*w.P-w.x := rfl
  have hc : w.c = 2*w.P+w.x := rfl
  obtain ⟨_,cov⟩ := (sg_iff S pos (sg S)).mp rfl
  have win (n : Nat) (hu : n < 5*w.P-w.x) (hn : w.word n ≠ 0) :
      ∃ d, S d ∧ (w.moves d ∨ d = 5*w.P-w.x) ∧ d ≤ n ∧ w.word (n-d) = 0 := by
    have hs : sg S n ≠ 0 := fun h => hn ((ho n hu).mp h)
    obtain ⟨d,hd,hl,he⟩ := cov n 0 (by omega)
    exact ⟨d,hd,onlyMoves d hd,hl,(ho _ (by omega)).mp he⟩
  have h₁ : S w.a := by
    obtain ⟨d,hd,hm,hl,_⟩ := win w.a (by omega) (w.nonzero_first _ (by omega) (by omega))
    unfold moves at hm
    rwa [show w.a = d by omega]
  have h₂ : S w.b := by
    obtain ⟨d,hd,hm,hl,he⟩ := win w.b (by omega) (w.nonzero_second _ (by omega) (by omega))
    unfold moves at hm
    have hn : d ≠ w.a := by
      intro h
      exact w.nonzero_first _ (by omega) (by omega) he
    rwa [show w.b = d by omega]
  have h₃ : S w.c := by
    obtain ⟨d,hd,hm,hl,he⟩ := win (3*w.P-1) (by omega) (w.nonzero_second _ (by omega) (by omega))
    unfold moves at hm
    have hn : d ≠ w.a := by
      intro h
      exact w.nonzero_second _ (by omega) (by omega) he
    have hn' : d ≠ w.b := by
      intro h
      exact w.nonzero_first _ (by omega) (by omega) he
    rwa [show w.c = d by omega]
  have base (d : Nat) (hd : w.moves d) : S d := by
    rcases hd with rfl|rfl|rfl <;> assumption
  by_cases he : S (5*w.P-w.x)
  · right
    funext d
    apply propext
    constructor
    · exact fun hd => onlyMoves d hd
    · rintro (hd|rfl)
      · exact base d hd
      · exact he
  · left
    funext d
    apply propext
    refine ⟨?_,base d⟩
    intro hd
    rcases onlyMoves d hd with hm|rfl
    · exact hm
    · exact (he hd).elim

/-- If all moves are at most 5P−x, even a finite prefix of outcomes
leaves at most the choice whether to include that last move. -/
theorem prefix_forces (S : Nat → Prop) (pos : ∀ d, S d → 0 < d)
    (small : ∀ d, S d → d ≤ 5*w.P-w.x)
    (ho : ∀ n, n < 5*w.P-w.x → (sg S n = 0 ↔ w.word n = 0)) :
    S = w.moves ∨ S = fun d => w.moves d ∨ d = 5*w.P-w.x := by
  apply w.forced S pos ho
  intro d hd
  apply w.early_moves d (small d hd)
  intro n hn hz he
  have ex := ((sg_iff S pos (sg S)).mp rfl).1 d hd n
  exact ex (((ho _ hn).mpr he).trans ((ho n (by omega)).mpr hz).symm)

/-- Complete restriction on rulesets, including unbounded ones. -/
theorem outcome_restrictions (S : Nat → Prop) (pos : ∀ d, S d → 0 < d)
    (ho : ∀ n, sg S n = 0 ↔ w.word n = 0) :
    S = w.moves ∨ (w.r = w.x ∧ S = fun d => w.moves d ∨ d = 5*w.P-w.x) := by
  have hp := w.hp
  have hx := w.hx
  have ha : w.a = w.P-w.x := rfl
  have hb : w.b = 2*w.P-w.x := rfl
  have hc : w.c = 2*w.P+w.x := rfl
  obtain ⟨ex,_⟩ := (sg_iff S pos (sg S)).mp rfl
  have onlyMoves (d : Nat) (hd : S d) : w.moves d ∨ (w.r = w.x ∧ d = 5*w.P-w.x) := by
    apply w.zero_restriction
    intro n hn hnd
    exact ex d hd n (((ho _).mpr hnd).trans ((ho _).mpr hn).symm)
  have hs := w.forced S pos (fun n _ => ho n)
    (fun d hd => (onlyMoves d hd).imp_right And.right)
  rcases hs with h|h
  · exact Or.inl h
  right
  refine ⟨?_,h⟩
  have ee : S (5*w.P-w.x) := by rw [h]; exact Or.inr rfl
  have hm := onlyMoves _ ee
  unfold moves at hm
  omega

end Ward.Params
