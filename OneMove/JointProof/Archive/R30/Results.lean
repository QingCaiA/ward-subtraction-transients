import Sampling
import Scale
import Delay

namespace Ward.Params

def make (P x : Nat) (hx : 0 < x) (hp : 4*x < P) : Params where
  P := P
  x := x
  k := P / (2*x)
  r := P % (2*x)
  hx := hx
  hp := hp
  hk := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  hr := Nat.mod_lt _ (by omega)
  eq := by rw [Nat.mul_comm]; exact (Nat.div_add_mod P (2*x)).symm

theorem parameters (w : Params) : w.P / (2*w.x) = w.k ∧ w.P % (2*w.x) = w.r := by
  have he := w.eq
  have hr := w.hr
  constructor
  · apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]
      omega
  · rw [he, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Original move variables and both period relations. The slice condition
is equivalent to c = 3b - 4a here. -/
theorem ward_slice (a b c : Nat) (hab : 2*a < b) (hbc : b < c) (hca : c < 3*a)
    (line : c-b = 2*(b-2*a)) :
    ∃ w : Params, w.a = a ∧ w.b = b ∧ w.c = c ∧ w.x = b-2*a ∧ w.P = b-a ∧
      w.k = (b-a)/(2*(b-2*a)) ∧ w.r = (b-a)%(2*(b-2*a)) ∧
      sg (fun d => d = a ∨ d = b ∨ d = c) = w.word ∧
      0 < w.qO ∧ w.qO < w.qG ∧ w.qG < b*c ∧
      (∀ s d, (0 < d ∧ ∀ n, s ≤ n → sg w.moves (n+d) = sg w.moves n) ↔
        0 < d ∧ w.qG ≤ s ∧ w.period ∣ d) ∧
      (∀ s d, (0 < d ∧ ∀ n, s ≤ n → (sg w.moves (n+d) = 0 ↔ sg w.moves n = 0)) ↔
        0 < d ∧ w.qO ≤ s ∧ w.period ∣ d) ∧
      0 < w.period ∧ c ≠ a+b ∧
      (w.period ∣ a+b ↔ w.r = 0) ∧ w.period ∣ a+c ∧ w.period ∣ b+c ∧
      w.period = Nat.gcd (if w.period ∣ a+b then a+b else 0)
        (Nat.gcd (if w.period ∣ a+c then a+c else 0) (if w.period ∣ b+c then b+c else 0)) := by
  let w := make (b-a) (b-2*a) (by omega) (by omega)
  have hx : w.x = b-2*a := rfl
  have hp : w.P = b-a := rfl
  have ha : w.a = a := by unfold Params.a; omega
  have hb : w.b = b := by unfold Params.b; omega
  have hc : w.c = c := by unfold Params.c; omega
  refine ⟨w,ha,hb,hc,hx,hp,rfl,rfl,?_⟩
  rw [← ha,← hb,← hc]
  exact ⟨w.formula,w.bounds.1,w.bounds.2.1,w.bounds.2.2,
    w.grundy_period_iff,w.outcome_period_iff,w.ward_case_II⟩

end Ward.Params
