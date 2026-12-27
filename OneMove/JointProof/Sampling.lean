import Identification
import Inverse

namespace Ward.Params

variable (w : Params)

theorem recognition (N : Nat) :
    (w.identifies Eq N ↔ w.hit < N) ∧
    (w.identifies (fun i j => (i = 0 ↔ j = 0)) N ↔ w.r ≠ w.x ∧ w.hit < N) :=
  w.identification w.formula N

/-- A bound on the first differing index, with units kept explicit so it
commutes with dilation. -/
theorem hit_envelope :
    50*w.x*w.hit + 12*w.x^2 ≤ 3*w.extra^2 + 41*w.x*w.extra ∧
    (50*w.x*w.hit + 12*w.x^2 = 3*w.extra^2 + 41*w.x*w.extra ↔ w.r = w.x) := by
  have hx := w.hx
  have he := w.eq
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  have ha : w.extra + w.x = 5*w.P := by unfold extra; omega
  by_cases h : w.r = w.x
  · have h₁ := Nat.mul_le_mul_right w.P (by omega : 1 ≤ 3*w.k+5)
    have hm : w.hit+w.x = (3*w.k+5)*w.P := by
      rw [hit,ite_eq_right (by omega),ite_eq_left h,finish]
      omega
    have eq : 50*w.x*w.hit + 12*w.x^2 = 3*w.extra^2 + 41*w.x*w.extra := by grind
    exact ⟨Nat.le_of_eq eq,iff_of_true eq h⟩
  have hm : w.hit ≤ (3*w.k+2)*w.P := by
    rw [hit,ite_eq_right h]
    split
    · rw [show 3*w.k+2 = (3*w.k-1)+3 by omega,Nat.add_mul]
      omega
    · exact Nat.le_refl _
  have hu := Nat.mul_le_mul_left (50*w.x) hm
  have ht := Nat.mul_lt_mul_of_pos_left (by omega : 2*w.x < 3*w.P) hx
  have hi : 50*w.x*((3*w.k+2)*w.P) + 12*w.x^2 + 25*(w.x*(3*w.P)) + 75*(w.r*w.P)
      = 3*w.extra^2 + 41*w.x*w.extra + 25*(w.x*(2*w.x)) := by grind
  have lt : 50*w.x*w.hit + 12*w.x^2 < 3*w.extra^2 + 41*w.x*w.extra := by omega
  exact ⟨Nat.le_of_lt lt,iff_of_false (Nat.ne_of_lt lt) h⟩

/-- Even when outcomes eventually distinguish the two games, primitive
triples of period two can need quadratically many observations. -/
theorem long_agreement (n d N : Nat) (h : 50*n < 3*d) :
    ∃ v : Params, N < v.extra ∧ Nat.gcd v.a (Nat.gcd v.b v.c) = 1 ∧
      v.period = 2 ∧ v.x = 1 ∧ v.r = 0 ∧
      50*v.hit + 4*v.extra + 7 = 3*v.extra^2 ∧ n*v.extra^2 < d*v.hit ∧
      (∀ i, i < v.hit → sg v.four i = sg v.moves i) ∧
      sg v.moves v.hit = 0 ∧ sg v.four v.hit ≠ 0 := by
  let v := evenExample (N+10*d)
  have hx : v.x = 1 := rfl
  have hr : v.r = 0 := rfl
  have hk : v.k = N+10*d+3 := rfl
  have hp : v.P = 2*(N+10*d+3) := rfl
  have he : v.extra + 1 = 5*v.P := by unfold extra; omega
  have hi : v.hit + v.P = 3*v.k*v.P := by
    rw [hit,ite_eq_left (by omega),Nat.sub_mul]
    have := Nat.mul_le_mul_right v.P (by omega : 1 ≤ 3*v.k)
    omega
  have eq : 50*v.hit + 4*v.extra + 7 = 3*v.extra^2 := by grind
  obtain ⟨_,_,_,hg,ht,_⟩ := v.fixed_two hx hr
  obtain ⟨h₀,_,h₁,_⟩ := v.first_difference v.formula
  refine ⟨v,by omega,hg,ht,hx,hr,eq,?_,h₀,h₁ (by omega)⟩
  have h₂ := Nat.mul_le_mul_right (v.extra^2) (by omega : 50*n+1 ≤ 3*d)
  have h₃ := Nat.mul_lt_mul_of_pos_right (by omega : 4*d+7 < v.extra) (by omega : 0 < v.extra)
  have h₄ := congrArg (fun t => d*t) eq
  grind

end Ward.Params
