import Periods
import Restrictions
import Pulse

namespace Ward.Params

variable (w : Params)

/-- All outcome-equivalent rulesets, without assuming finiteness. -/
theorem outcome_classification (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) :
    (∀ n, sg S n = 0 ↔ sg w.moves n = 0) ↔
      S = w.moves ∨ (w.r = w.x ∧ S = w.four) := by
  constructor
  · rw [w.formula]
    exact w.outcome_restrictions S pos
  · rintro (rfl | ⟨h, rfl⟩) n
    · rfl
    · exact (w.extra_effect h w.formula n).2.2

theorem single_change (h : w.r = w.x) :
    sg w.four = w.perturbed ∧
    w.finish = w.qG + 3*w.P ∧
    (∀ n, (w.finish-w.x ≤ n ∧ n < w.finish → sg w.moves n = 2 ∧ sg w.four n = 3) ∧
      (¬(w.finish-w.x ≤ n ∧ n < w.finish) → sg w.four n = sg w.moves n) ∧
      (sg w.four n = 0 ↔ sg w.moves n = 0)) ∧
    (∀ s d, (0 < d ∧ ∀ n, s ≤ n → sg w.four (n+d) = sg w.four n) ↔
      0 < d ∧ w.qG + 3*w.P ≤ s ∧ w.P ∣ d) := by
  refine ⟨w.four_sg h w.formula,w.finish_delay h,w.extra_effect h w.formula,?_⟩
  intro s d
  have := w.hx
  rw [w.extra_period_iff h w.formula,w.grundy_period_iff,w.finish_delay h,
    period,ite_eq_right (by omega)]
  omega

private theorem distinct (h : w.r = w.x) : sg w.four ≠ sg w.moves := by
  have hx := w.hx
  have hp := w.hp
  have hf := w.finish_delay h
  have h₁ := (w.extra_effect h w.formula (w.finish-1)).1 (by unfold pulse; omega)
  intro he
  rw [he] at h₁
  omega

theorem sg_classification (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) :
    sg S = sg w.moves ↔ S = w.moves := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases (w.outcome_classification S pos).mp (by rw [h]; simp) with h₁ | ⟨hr,rfl⟩
  · exact h₁
  · exact (w.distinct hr h).elim

theorem rigidity_iff :
    (∀ S : Nat → Prop, (∀ d, S d → 0 < d) →
      (∀ n, sg S n = 0 ↔ sg w.moves n = 0) → sg S = sg w.moves) ↔ w.r ≠ w.x := by
  constructor
  · intro rigid h
    have hx := w.hx
    have hp := w.hp
    apply w.distinct h
    exact rigid w.four (by unfold four extra moves a b c; intros; omega)
      (fun n => (w.extra_effect h w.formula n).2.2)
  · intro h S pos ho
    rcases (w.outcome_classification S pos).mp ho with rfl|⟨he,_⟩
    · rfl
    · exact (h he).elim

end Ward.Params
