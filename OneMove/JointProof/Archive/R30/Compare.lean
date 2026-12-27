import Results
import Prefixes
import Period

/- The imports Prefixes and Period are from the pinned subtraction-intervals
   project. They are built from the original sources by verify.py. -/

namespace Ward.Params

variable (w : Params)

def band18 : Band.Params where
  a := w.a
  b := w.b
  c := w.c
  x := w.x
  y := 2*w.x
  z := w.P-4*w.x
  hx := w.hx
  hy := by have := w.hx; omega
  hz := by have := w.hp; omega
  ha := by have := w.hp; unfold a; omega
  hb := w.geometry.2.2.2.2.1
  hc := w.geometry.2.2.2.2.2.1

def interval (d : Nat) := d = w.a ∨ w.b ≤ d ∧ d ≤ w.c

/-- Bridge through exclusion and coverage, without relying on definitional
equality of separately compiled recursive definitions. -/
theorem legacy_sg (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) : sg S = Band.sg S := by
  exact (sg_iff _ pos _).mpr ((Band.sg_iff _ pos _).mp rfl)

theorem interval_periods (s d : Nat) :
    0 < w.band18.period ∧
    ((0 < d ∧ ∀ n, s ≤ n → sg w.interval (n+d) = sg w.interval n) ↔
      0 < d ∧ w.band18.grundyStart ≤ s ∧ w.band18.period ∣ d) ∧
    ((0 < d ∧ ∀ n, s ≤ n → (sg w.interval (n+d) = 0 ↔ sg w.interval n = 0)) ↔
      0 < d ∧ w.band18.outcomeStart ≤ s ∧ w.band18.period ∣ d) := by
  rw [show w.interval = w.band18.band from rfl,
      legacy_sg _ w.band18.band_pos, w.band18.band_sg]
  exact ⟨w.band18.period_pos,w.band18.grundy_period_iff s d,w.band18.outcome_period_iff s d⟩

theorem first_divergence :
    (∀ n, n < 4*w.P-2*w.x → sg w.moves n = sg w.interval n) ∧
    sg w.moves (4*w.P-2*w.x) = 0 ∧ sg w.interval (4*w.P-2*w.x) = 4 := by
  have hx := w.hx
  have hp := w.hp
  have pos : ∀ d, w.moves d → 0 < d := by unfold moves a b c; intros; omega
  have eq : 4*w.P-2*w.x = 2*w.band18.a+w.band18.b+w.band18.x := by
    change _ = 2*w.a+w.b+w.x
    unfold a b
    omega
  rw [eq,legacy_sg _ pos,show w.interval = w.band18.band from rfl,
      legacy_sg _ w.band18.band_pos,w.band18.band_sg]
  exact w.band18.triple_break (show w.x < 2*w.x by omega)

theorem interval_data :
    w.band18.period = (if w.P < 6*w.x then 4*w.P else
      if w.P = 6*w.x then 8*w.x else 3*w.P-2*w.x) ∧
    w.band18.outcomeStart = w.b + min (2*w.x) (w.P-4*w.x) ∧
    w.band18.grundyStart = 4*w.P-w.x-(5*w.x-w.P) := by
  have hx := w.hx
  have hp := w.hp
  simp only [Band.Params.period,Band.Params.span,Band.Params.outcomeStart,
    Band.Params.grundyStart,band18,a,b,c]
  grind (splits := 30) -ring only

/-- Filling the interval strictly increases the common period and
makes even the SG onset earlier than the original outcome onset. -/
theorem comparison :
    w.period < w.band18.period ∧
    w.band18.outcomeStart < w.band18.grundyStart ∧
    w.band18.grundyStart < w.qO ∧ w.qO < w.qG ∧
    (w.period ∣ w.band18.period ↔ w.r = 0 ∨ w.k = 2) := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  have he := w.eq
  have hk2 : w.P < 6*w.x ↔ w.k = 2 := by
    constructor
    · intro h
      by_cases h' : 3 ≤ w.k
      · have := Nat.mul_le_mul_right (2*w.x) h'
        omega
      omega
    · intro h
      rw [h] at he
      omega
  have hq : 5*w.P ≤ w.qO := by
    unfold qO
    split
    · have hn : w.k ≠ 2 := by intro h; rw [h] at he; omega
      have := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k-4)
      omega
    · have := Nat.mul_le_mul_right w.P (by omega : 5 ≤ 3*w.k-1)
      omega
  obtain ⟨hi,ho,hg⟩ := w.interval_data
  refine ⟨?_,?_,by omega,w.bounds.2.1,?_⟩
  · rw [period,hi]
    split <;> split <;> (try split) <;> omega
  · unfold b at ho
    omega
  rw [hi,period]
  by_cases h : w.r = 0
  · rw [ite_eq_left h]
    have hd := w.collapse_iff.mpr h
    refine iff_of_true ?_ (Or.inl h)
    split
    · exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
    split
    · exact ⟨4, by omega⟩
    · exact Nat.dvd_sub (Nat.dvd_trans hd (Nat.dvd_mul_left _ _)) (Nat.dvd_refl _)
  rw [ite_eq_right h]
  by_cases h' : w.P < 6*w.x
  · rw [ite_eq_left h']
    exact iff_of_true (Nat.dvd_mul_left _ 4) (by omega)
  have hn : w.P ≠ 6*w.x := by
    intro heq
    exact h (w.collapse_iff.mp ⟨3,by omega⟩)
  rw [ite_eq_right h',ite_eq_right hn]
  refine iff_of_false ?_ (by omega)
  intro hd
  have hf := Nat.dvd_sub (Nat.dvd_mul_left w.P 3) hd
  rw [show 3*w.P-(3*w.P-2*w.x) = 2*w.x by omega] at hf
  have := Nat.le_of_dvd (by omega : 0 < 2*w.x) hf
  omega

/-- A single interior move increases both least periods and decreases both
earliest onsets by arbitrarily large factors, simultaneously. -/
theorem one_move (N : Nat) :
    ∃ w : Params, w.x = 1 ∧ w.r = 0 ∧ w.c > N ∧
      Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧
      w.b < w.b+1 ∧ w.b+1 < w.c ∧
      w.interval = (fun d => w.moves d ∨ d = w.b+1) ∧
      w.period = 2 ∧ N*w.period < w.band18.period ∧
      N*w.band18.grundyStart < w.qO ∧
      N*w.band18.outcomeStart < w.qO ∧ N*w.band18.grundyStart < w.qG := by
  let w := evenExample (2*N+1)
  have hx : w.x = 1 := rfl
  have hr : w.r = 0 := rfl
  have hk : w.k = 2*N+1+3 := rfl
  have hp : w.P = 2*(2*N+1+3) := rfl
  obtain ⟨_,_,hc,hg,h₂,_⟩ := w.fixed_two hx hr
  have he := w.geometry.2.2.2.2.2.1
  have hi := w.interval_data.1
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at hi
  have ht : N*w.band18.grundyStart < w.qO := by
    have hb : w.band18.grundyStart ≤ 4*w.P := by have := w.interval_data.2.2; omega
    have hu := Nat.mul_le_mul_left N hb
    rw [← Nat.mul_assoc] at hu
    have hl := Nat.mul_lt_mul_of_pos_right (by omega : N*4 < 3*w.k-4) (by omega : 0 < w.P)
    rw [qO,ite_eq_left hr]
    omega
  have ho := Nat.mul_le_mul_left N (Nat.le_of_lt w.comparison.2.1)
  have hq := w.bounds.2.1
  exact ⟨w,hx,hr,by omega,hg,by omega,by omega,
    by funext d; apply propext; unfold interval moves; omega,
    h₂,by rw [h₂]; omega,ht,by omega,by omega⟩

end Ward.Params
