import Arithmetic

namespace Ward.Params

private theorem a_formula (w : Params) : w.a = (2*w.k-1)*w.x + w.r := by
  have eq : 2*w.k*w.x = w.k*(2*w.x) := by grind
  have low := Nat.mul_le_mul_right w.x (show 1 ≤ 2*w.k by have := w.hk; omega)
  have := w.eq
  unfold a
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- At fixed quotient k the excess of the onset difference over 3a
is positive but strictly less than a/(2k-1). -/
theorem delay_range (w : Params) (hr : w.r ≠ 0) :
    3*w.a < w.qG - w.qO ∧
    (2*w.k-1)*(w.qG - w.qO - 3*w.a) < w.a := by
  obtain ⟨h,_,_⟩ := w.delay.2 hr
  have hu := Nat.mul_le_mul_left (2*w.k-1)
    (Nat.sub_le w.x (w.r-w.x))
  have ha := w.a_formula
  have h₁ : w.qG - w.qO - 3*w.a = w.x - (w.r - w.x) := by omega
  rw [h₁]
  have := w.hx
  have := w.hr
  omega

private theorem ratio_bound {k n d : Nat} (w : Params) (hk : w.k = k)
    (hr : w.r ≠ 0) (hd : 0 < d)
    (he : d*(w.qG - w.qO) = (3*d+n)*w.a) :
    0 < n ∧ (2*k-1)*n < d := by
  obtain ⟨lo,hi⟩ := w.delay_range hr
  rw [hk] at hi
  have ee : d*(w.qG - w.qO - 3*w.a) = n*w.a := by
    rw [Nat.mul_sub,he,Nat.add_mul,show d*(3*w.a) = 3*d*w.a by grind]
    omega
  constructor
  · have := Nat.mul_pos hd (show 0 < w.qG - w.qO - 3*w.a by omega)
    rw [ee] at this
    exact Nat.pos_of_mul_pos_right this
  · have hmul := Nat.mul_lt_mul_of_pos_left hi hd
    rw [show d*((2*k-1)*(w.qG - w.qO - 3*w.a)) =
        (2*k-1) * (d*(w.qG - w.qO - 3*w.a)) by grind, ee, ← Nat.mul_assoc] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul

private theorem normalize {k n d x r : Nat} (hk : 2 ≤ k)
    (hr : 0 < r) (hr' : r < 2*x)
    (he : d*(x-(r-x)) = n*((2*k-1)*x+r)) :
    ∃ w : Params, w.k = k ∧ w.r ≠ 0 ∧ Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧
      d*(w.qG-w.qO) = (3*d+n)*w.a := by
  let g := Nat.gcd x r
  let X := x / g
  let R := r / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : g * X = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x r)
  have er : g * R = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right x r)
  have ux : 0 < X := Nat.pos_of_mul_pos_left (by omega : 0 < g*X)
  have ur : 0 < R := Nat.pos_of_mul_pos_left (by omega : 0 < g*R)
  have ul : R < 2*X := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [er,show g*(2*X) = 2*(g*X) by grind,ex]
    exact hr'
  have l := Nat.mul_le_mul_right (2*X) hk
  let w : Params := {
    P := k*(2*X)+R, x := X, k := k, r := R, hx := ux, hp := by omega,
    hk := hk, hr := ul, eq := rfl }
  refine ⟨w,rfl,by exact Nat.ne_of_gt ur,?_,?_⟩
  · rw [w.move_gcd]
    change Nat.gcd (k*(2*X)+R) X = 1
    rw [show k*(2*X)+R = R+(k*2)*X by grind, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
    exact Nat.coprime_div_gcd_div_gcd hg
  · have h := (w.delay.2 (Nat.ne_of_gt ur)).1
    have hw : w.a = (2*k-1)*X+R := w.a_formula
    have scaled : d*(X-(R-X)) = n*((2*k-1)*X+R) := by
      apply Nat.mul_left_cancel hg
      rw [Nat.mul_left_comm g d, Nat.mul_sub g, Nat.mul_sub g, ex, er,
          Nat.mul_left_comm g n, Nat.mul_add, Nat.mul_left_comm g (2*k-1), ex, er]
      exact he
    have dd : w.qG - w.qO = 3*w.a + (X-(R-X)) := by
      change w.qG = w.qO + 3*w.a + (X-(R-X)) at h
      omega
    rw [dd,Nat.mul_add,scaled,← hw,Nat.add_mul]
    grind

private theorem realize {k n d : Nat} (hk : 2 ≤ k)
    (hn : 0 < n) (lim : (2*k-1)*n < d) :
    ∃ w : Params, w.k = k ∧ w.r ≠ 0 ∧ Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧
      d*(w.qG-w.qO) = (3*d+n)*w.a := by
  let j := 2*k-1
  change j*n < d at lim
  by_cases h : d ≤ j*n + n
  · -- The remainder is at most x.
    apply normalize (x := n) (r := d-j*n) hk (by omega) (by omega)
    rw [show d-j*n-n = 0 by omega, Nat.sub_zero,
        show (2*k-1)*n + (d-j*n) = d by change j*n + _ = d; omega, Nat.mul_comm]
  · -- The remainder exceeds x.
    apply normalize (x := d+n) (r := 2*d-j*n) hk (by omega) (by omega)
    have eq : d+n-(2*d-j*n-(d+n)) = (j+2)*n := by rw [Nat.add_mul]; omega
    have eq' : j*(d+n)+(2*d-j*n) = (j+2)*d := by rw [Nat.mul_add,Nat.add_mul]; omega
    change d*(d+n-(2*d-j*n-(d+n))) = n*(j*(d+n)+(2*d-j*n))
    rw [eq,eq']
    grind

/-- For each fixed quotient k, the relative onset difference
(qG - qO)/a on the nonzero-remainder branch takes every rational value
3+n/d strictly between 3 and 3+1/(2k−1), even for primitive triples. -/
theorem delay_spectrum (k n d : Nat) (hk : 2 ≤ k) (hd : 0 < d) :
    (∃ w : Params, w.k = k ∧ w.r ≠ 0 ∧ Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧
      d*(w.qG-w.qO) = (3*d+n)*w.a) ↔
    0 < n ∧ (2*k-1)*n < d := by
  constructor
  · rintro ⟨w,he,hr,_,eq⟩
    exact ratio_bound w he hr hd eq
  · rintro ⟨hn,lim⟩
    exact realize hk hn lim



private def residual (w : Params) := w.x - (w.r - w.x)

private theorem residual_bounds (w : Params) :
    w.residual ≤ w.x ∧ w.residual + w.a ≤ (2*w.k+1)*w.x ∧
      (w.residual = w.x ∨ w.residual + w.a = (2*w.k+1)*w.x) := by
  have h := w.a_formula
  have hk := w.hk
  have hr := w.hr
  rw [show 2*w.k + 1 = (2*w.k-1)+2 by omega, Nat.add_mul]
  unfold residual
  omega

private theorem residual_strict {u v : Params} (hk : u.k = v.k) (h : u.x*v.a < v.x*u.a) :
    u.residual*v.a < v.residual*u.a := by
  obtain ⟨h₁,h₂,_⟩ := u.residual_bounds
  rcases v.residual_bounds.2.2 with he|he
  · rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) h
  · rw [hk] at h₂
    have hi := Nat.mul_le_mul_right v.a h₂
    have hj := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*v.k+1 by omega)
    rw [Nat.add_mul,Nat.mul_assoc (2*v.k+1)] at hi
    rw [← Nat.mul_assoc (2*v.k+1) v.x,← he,Nat.add_mul v.residual,Nat.mul_comm v.a] at hj
    omega

private theorem prim_pair (w : Params) (h : Nat.gcd w.a (Nat.gcd w.b w.c) = 1) :
    Nat.Coprime w.a w.x := by
  rw [w.move_gcd,show w.P = w.a+w.x by unfold a; have := w.hp; omega,
    Nat.gcd_add_self_left] at h
  exact h

/-- At fixed quotient, two nonzero-remainder primitive games with the
same relative delay are identical. -/
theorem delay_unique {u v : Params} (hk : u.k = v.k) (hu : u.r ≠ 0) (hv : v.r ≠ 0)
    (gu : Nat.gcd u.a (Nat.gcd u.b u.c) = 1) (gv : Nat.gcd v.a (Nat.gcd v.b v.c) = 1)
    (hd : (u.qG-u.qO)*v.a = (v.qG-v.qO)*u.a) : u = v := by
  have eu : u.qG-u.qO = 3*u.a+u.residual := by
    have := (u.delay.2 hu).1
    unfold residual
    omega
  have ev : v.qG-v.qO = 3*v.a+v.residual := by
    have := (v.delay.2 hv).1
    unfold residual
    omega
  rw [eu,ev,Nat.add_mul,Nat.add_mul,
    show 3*u.a*v.a = 3*v.a*u.a by grind] at hd
  have eq : u.x*v.a = v.x*u.a := by
    rcases Nat.lt_trichotomy (u.x*v.a) (v.x*u.a) with h|h|h
    · have := residual_strict hk h
      omega
    · exact h
    · have := residual_strict hk.symm h
      omega
  have e₁ : u.a = v.a := by
    apply Nat.dvd_antisymm
    · apply (u.prim_pair gu).dvd_of_dvd_mul_left
      rw [eq]
      exact Nat.dvd_mul_left _ _
    · apply (v.prim_pair gv).dvd_of_dvd_mul_left
      rw [← eq]
      exact Nat.dvd_mul_left _ _
  rw [e₁] at eq
  have e₂ := Nat.mul_right_cancel v.geometry.1 eq
  have e₃ : u.P = v.P := by
    have := u.hp
    have := v.hp
    unfold a at e₁
    omega
  have e₄ : u.r = v.r := by
    have e := u.eq
    rw [e₃,e₂,hk] at e
    have := v.eq
    omega
  cases u
  cases v
  simp only at hk e₂ e₃ e₄
  subst_vars
  rfl

end Ward.Params
