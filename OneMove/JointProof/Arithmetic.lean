import Data

namespace Ward.Params

variable (w : Params)

theorem geometry :
    0 < w.a ∧ 2*w.a < w.b ∧ w.b < w.c ∧ w.c < 3*w.a ∧
    w.b = 2*w.a + w.x ∧ w.c = w.b + 2*w.x ∧
    w.a + w.c = w.P*3 ∧ w.b + w.c = w.P*4 := by
  have := w.hx
  have := w.hp
  unfold a b c
  omega

theorem cross_gcd : Nat.gcd (w.a+w.c) (w.b+w.c) = w.P := by
  obtain ⟨_,_,_,_,_,_,e₁,e₂⟩ := w.geometry
  rw [e₁, e₂, Nat.gcd_mul_left, show Nat.gcd 3 4 = 1 by decide, Nat.mul_one]

theorem collapse_iff : 2*w.x ∣ w.P ↔ w.r = 0 := by
  have he := w.eq
  constructor
  · intro hd
    have hr := Nat.dvd_sub hd (Nat.dvd_mul_left (2*w.x) w.k)
    rw [show w.P - w.k*(2*w.x) = w.r by omega] at hr
    exact Nat.eq_zero_of_dvd_of_lt hr w.hr
  · intro h
    rw [he, h, Nat.add_zero]
    exact Nat.dvd_mul_left _ _

private theorem selected :
    (w.period ∣ w.a+w.b ↔ w.r = 0) ∧
    w.period ∣ w.a+w.c ∧ w.period ∣ w.b+w.c := by
  have hx := w.hx
  have hp := w.hp
  obtain ⟨_,_,_,_,_,_,e₁,e₂⟩ := w.geometry
  have h₃ : w.a+w.b + 2*w.x = w.P*3 := by unfold a b; omega
  have hd : w.period ∣ w.P := by
    unfold period
    split
    · exact w.collapse_iff.mpr ‹_›
    · exact Nat.dvd_refl _
  have ha := Nat.dvd_trans hd (Nat.dvd_mul_right _ 3)
  have hb := Nat.dvd_trans hd (Nat.dvd_mul_right _ 4)
  rw [e₁,e₂]
  refine ⟨⟨?_,?_⟩,ha,hb⟩
  · intro h
    have h₂ := Nat.dvd_sub ha h
    rw [show w.P*3 - (w.a+w.b) = 2*w.x by omega] at h₂
    apply Classical.byContradiction
    intro hr
    rw [period, ite_eq_right hr] at h₂
    have := Nat.le_of_dvd (by omega : 0 < 2*w.x) h₂
    omega
  · intro h
    have h₂ : w.period ∣ 2*w.x := by simp [period,h]
    have h₄ := Nat.dvd_sub ha h₂
    rwa [show w.P*3 - 2*w.x = w.a+w.b by omega] at h₄

/-- Ward's selected-sum gcd, with the selection rule for each sum. -/
theorem ward_case_II :
    0 < w.period ∧ w.c ≠ w.a+w.b ∧
    (w.period ∣ w.a+w.b ↔ w.r = 0) ∧
    w.period ∣ w.a+w.c ∧ w.period ∣ w.b+w.c ∧
    w.period = Nat.gcd (if w.period ∣ w.a+w.b then w.a+w.b else 0)
      (Nat.gcd (if w.period ∣ w.a+w.c then w.a+w.c else 0)
        (if w.period ∣ w.b+w.c then w.b+w.c else 0)) := by
  have hx := w.hx
  have hp := w.hp
  obtain ⟨_,_,_,hc,_,_,_,_⟩ := w.geometry
  obtain ⟨hab,hac,hbc⟩ := w.selected
  refine ⟨by unfold period; split <;> omega, by have := w.geometry; omega, hab, hac, hbc, ?_⟩
  rw [ite_eq_left hac, ite_eq_left hbc, w.cross_gcd]
  by_cases hr : w.r = 0
  · have hd := hab.mpr hr
    rw [ite_eq_left hd]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd hd (by rw [period, ite_eq_left hr]; exact w.collapse_iff.mpr hr)
    · have h₁ := Nat.gcd_dvd_left (w.a+w.b) w.P
      have h₂ := Nat.gcd_dvd_right (w.a+w.b) w.P
      have h₃ := Nat.dvd_sub (Nat.dvd_trans h₂ (Nat.dvd_mul_right w.P 3)) h₁
      rwa [show w.P*3 - (w.a+w.b) = w.period by
        unfold a b period
        rw [ite_eq_left hr]
        omega] at h₃
  · rw [ite_eq_right (fun h => hr (hab.mp h)), Nat.gcd_zero_left, period, ite_eq_right hr]

/-- The outcome-to-SG delay is a single small move on the collapsed
branch. It is strictly between three and ten thirds of that move otherwise. -/
theorem delay :
    (w.r = 0 → w.qG = w.qO + w.a) ∧
    (w.r ≠ 0 → w.qG = w.qO + 3*w.a + (w.x - (w.r - w.x)) ∧
      w.qO + 3*w.a < w.qG ∧ 3*w.qG < 3*w.qO + 10*w.a) := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  unfold qO qG a
  constructor
  · intro h
    rw [ite_eq_left h, ite_eq_left h,
      show 3*w.k-3 = (3*w.k-4)+1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · intro h
    rw [ite_eq_right h, ite_eq_right h,
      show 3*w.k+2 = (3*w.k-1)+3 by omega, Nat.add_mul]
    omega

private theorem qG_upper : w.qG ≤ (3*w.k+2)*w.P := by
  unfold qG
  split
  · have hk := w.hk
    have hp := w.hp
    rw [show 3*w.k+2 = (3*w.k-3)+5 by omega, Nat.add_mul]
    omega
  · omega

theorem bounds : 0 < w.qO ∧ w.qO < w.qG ∧ w.qG < w.b*w.c := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have he := w.eq
  have ha := w.geometry.1
  have h₁ : 0 < w.qO := by unfold qO; split <;> omega
  have h₂ : w.qO < w.qG := by
    by_cases h : w.r = 0
    · have := w.delay.1 h
      omega
    · have := w.delay.2 h
      omega
  refine ⟨h₁,h₂,?_⟩
  have hm := Nat.mul_le_mul_left w.k (by omega : 2 ≤ 2*w.x)
  have h₃ : 3*w.k+2 ≤ 2*w.P := by omega
  have h₄ : 2*w.P < w.c := by unfold c; omega
  have h₅ : w.P < w.b := by unfold b; omega
  have h₆ := Nat.le_trans w.qG_upper (Nat.mul_le_mul_right w.P h₃)
  rw [Nat.mul_comm w.b]
  exact Nat.lt_of_le_of_lt h₆
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h₄))
       (Nat.mul_lt_mul_of_pos_left h₅ (by omega)))

/-- Dilation is detected by the two parameters alone. -/
theorem move_gcd :
    Nat.gcd w.a (Nat.gcd w.b w.c) = Nat.gcd w.P w.x := by
  have hx := w.hx
  have hp := w.hp
  apply Nat.dvd_antisymm
  · have ha := Nat.gcd_dvd_left w.a (Nat.gcd w.b w.c)
    have hb := Nat.dvd_trans (Nat.gcd_dvd_right w.a (Nat.gcd w.b w.c))
      (Nat.gcd_dvd_left w.b w.c)
    have hd := Nat.dvd_sub hb ha
    rw [show w.b - w.a = w.P by unfold b a; omega] at hd
    have he := Nat.dvd_sub hd ha
    rw [show w.P - w.a = w.x by unfold a; omega] at he
    exact Nat.dvd_gcd hd he
  · have hd := Nat.gcd_dvd_left w.P w.x
    have he := Nat.gcd_dvd_right w.P w.x
    have hf := Nat.dvd_trans hd (Nat.dvd_mul_left w.P 2)
    exact Nat.dvd_gcd (Nat.dvd_sub hd he)
      (Nat.dvd_gcd (Nat.dvd_sub hf he) (Nat.dvd_add hf he))

/-- An unconditional dilation-invariant form, with the parity statement
restricted to triples in lowest terms. -/
theorem flammenkamp_six :
    w.c ≠ w.a+w.b ∧ w.qO < w.b*w.c ∧
    (w.period ∣ w.a+w.b ∨ w.period ∣ w.a+w.c ∨ w.period ∣ w.b+w.c) ∧
    w.period < w.a+w.b ∧ w.period < w.a+w.c ∧ w.period < w.b+w.c ∧
    ((¬ w.period ∣ w.a+w.b) ∧ w.period ∣ w.a+w.c ∧ w.period ∣ w.b+w.c ∧
        w.period = Nat.gcd (w.a+w.c) (w.b+w.c) ∨
      w.period ∣ w.a+w.b ∧ w.period ∣ w.a+w.c ∧ w.period ∣ w.b+w.c ∧
        w.period = 2 * Nat.gcd w.a (Nat.gcd w.b w.c) ∧
        (Nat.gcd w.a (Nat.gcd w.b w.c) = 1 →
          w.a % 2 = 1 ∧ w.b % 2 = 1 ∧ w.c % 2 = 1)) := by
  have hx := w.hx
  have hp := w.hp
  obtain ⟨_,hne,hab,hac,hbc,_⟩ := w.ward_case_II
  obtain ⟨_,h₁,h₂⟩ := w.bounds
  have h₃ : w.period ≤ w.P := by unfold period; split <;> omega
  refine ⟨hne,by omega,Or.inr (Or.inl hac),by unfold a b; omega,
    by unfold a c; omega,by unfold b c; omega,?_⟩
  by_cases hr : w.r = 0
  · right
    have hd := w.collapse_iff.mpr hr
    have hg := w.move_gcd.trans (Nat.gcd_eq_right
      (Nat.dvd_trans (Nat.dvd_mul_left w.x 2) hd))
    refine ⟨hab.mpr hr,hac,hbc,by rw [period,ite_eq_left hr,hg],?_⟩
    intro h
    have h₄ : w.x = 1 := hg.symm.trans h
    rw [h₄] at hd
    unfold a b c
    omega
  · left
    exact ⟨fun h => hr (hab.mp h),hac,hbc, by rw [period,ite_eq_right hr,w.cross_gcd]⟩

/-- The branch of primitive triples with constant least period two. -/
theorem fixed_two (hx : w.x = 1) (hr : w.r = 0) :
    w.a + 1 = 2*w.k ∧ w.b + 1 = 4*w.k ∧ w.c = 4*w.k + 1 ∧
    Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧ w.period = 2 ∧
    w.qG + 6*w.k = 6*w.k^2 + 2 ∧ w.qO + 8*w.k = 6*w.k^2 + 3 ∧
    8*w.qG + 18*w.c = 3*w.c^2 + 31 ∧ 8*w.qO + 22*w.c = 3*w.c^2 + 43 := by
  have hk := w.hk
  have he := w.eq
  rw [hx,hr] at he
  have ha : w.a + 1 = 2*w.k := by unfold a; omega
  have hb : w.b + 1 = 4*w.k := by unfold b; omega
  have hc : w.c = 4*w.k + 1 := by unfold c; omega
  have hg : w.qG + 6*w.k = 6*w.k^2 + 2 := by
    rw [qG,ite_eq_left hr,hx,he,Nat.sub_mul]
    have ht := Nat.mul_le_mul_right (w.k*(2*1)+0) (by omega : 3 ≤ 3*w.k)
    grind
  have ho : w.qO + 8*w.k = 6*w.k^2 + 3 := by
    rw [qO,ite_eq_left hr,hx,he,Nat.sub_mul]
    have ht := Nat.mul_le_mul_right (w.k*(2*1)+0) (by omega : 4 ≤ 3*w.k)
    grind
  exact ⟨ha,hb,hc,by simp [w.move_gcd,hx],by simp [period,hr,hx],hg,ho,
    by grind,by grind⟩

/-- The other branch at unit spacing simultaneously attains both quadratic bounds. -/
theorem unit_odd (hx : w.x = 1) (hr : w.r = 1) :
    w.a = 2*w.k ∧ w.b = 4*w.k + 1 ∧ w.c = 4*w.k + 3 ∧
    Nat.gcd w.a (Nat.gcd w.b w.c) = 1 ∧ w.period = 2*w.k + 1 ∧
    w.qG = 6*w.k^2 + 7*w.k + 2 ∧ w.qO = 6*w.k^2 + w.k + 1 ∧
    8*w.qG + 4*w.c = 3*w.c^2 + 1 ∧ 8*w.qO + 16*w.c = 3*w.c^2 + 29 := by
  have hk := w.hk
  have he := w.eq
  rw [hx,hr] at he
  have ha : w.a = 2*w.k := by unfold a; omega
  have hb : w.b = 4*w.k + 1 := by unfold b; omega
  have hc : w.c = 4*w.k + 3 := by unfold c; omega
  have hg : w.qG = 6*w.k^2 + 7*w.k + 2 := by
    rw [qG,ite_eq_right (by omega),hx,hr,he]
    grind
  have ho : w.qO = 6*w.k^2 + w.k + 1 := by
    rw [qO,ite_eq_right (by omega),hx,hr,he,Nat.sub_mul]
    have ht := Nat.mul_le_mul_right (w.k*(2*1)+1) (by omega : 1 ≤ 3*w.k)
    grind
  exact ⟨ha,hb,hc,by simp [w.move_gcd,hx],
    by rw [period,ite_eq_right (by omega)]; omega,hg,ho,by grind,by grind⟩

/-- Sharp upper bounds in terms of the largest move, and both equality cases. -/
theorem sharp_envelope :
    8*w.qG + 4*w.c ≤ 3*w.c^2 + 1 ∧
    8*w.qO + 16*w.c ≤ 3*w.c^2 + 29 ∧
    (8*w.qG + 4*w.c = 3*w.c^2 + 1 ↔ w.x = 1 ∧ w.r = 1) ∧
    (8*w.qO + 16*w.c = 3*w.c^2 + 29 ↔ w.x = 1 ∧ w.r = 1) := by
  have hx := w.hx
  have hp := w.hp
  have hk := w.hk
  have hr := w.hr
  have hc : w.c = 2*w.P+w.x := rfl
  by_cases h : w.x = 1
  · by_cases hz : w.r = 0
    · obtain ⟨_,_,_,_,_,_,_,h₁,h₂⟩ := w.fixed_two h hz
      omega
    · obtain ⟨_,_,_,_,_,_,_,h₁,h₂⟩ := w.unit_odd h (by omega)
      omega
  have he := w.eq
  have hm := Nat.mul_le_mul_left w.k (by omega : 4 ≤ 2*w.x)
  have hg := Nat.le_trans w.qG_upper (Nat.mul_le_mul_right w.P (by omega : 3*w.k+2 ≤ w.P))
  have ho := w.bounds.2.1
  have ht : 2*w.P ≤ w.c := by omega
  have h₁ := Nat.mul_le_mul ht ht
  have h₂ := Nat.mul_le_mul_right w.c (by omega : 16 ≤ w.c)
  rw [show 2*w.P*(2*w.P) = 4*(w.P*w.P) by grind] at h₁
  rw [Nat.pow_two]
  omega

/-- Primitive examples with constant period and growing largest move. -/
def evenExample (j : Nat) : Params where
  P := 2*(j+3)
  x := 1
  k := j+3
  r := 0
  hx := by decide
  hp := by omega
  hk := by omega
  hr := by decide
  eq := by omega

/-- Primitive examples with equality in both upper bounds. -/
def oddExample (j : Nat) : Params where
  P := 2*(j+2)+1
  x := 1
  k := j+2
  r := 1
  hx := by decide
  hp := by omega
  hk := by omega
  hr := by decide
  eq := by omega

theorem envelope_attained (N : Nat) :
    ∃ v : Params, N < v.c ∧ Nat.gcd v.a (Nat.gcd v.b v.c) = 1 ∧
      8*v.qG + 4*v.c = 3*v.c^2 + 1 ∧ 8*v.qO + 16*v.c = 3*v.c^2 + 29 := by
  let v := oddExample N
  obtain ⟨_,_,hc,hg,_,_,_,h₁,h₂⟩ := v.unit_odd rfl rfl
  exact ⟨v,by have : v.k = N+2 := rfl; omega,hg,h₁,h₂⟩

/-- For every rational coefficient strictly below 3/8 and every size cutoff,
both onsets beat that multiple of the square of the largest move. The examples
are primitive and have the same least period two. -/
theorem quadratic_sharp (n d N : Nat) (h : 8*n < 3*d) :
    ∃ v : Params, N < v.c ∧ Nat.gcd v.a (Nat.gcd v.b v.c) = 1 ∧
      v.period = 2 ∧ n*v.c^2 < d*v.qO ∧ d*v.qO < d*v.qG := by
  let v := evenExample (N+22*d)
  obtain ⟨_,_,hc,hg,hp,_,_,_,he⟩ := v.fixed_two rfl rfl
  have hk : v.k = N + 22*d + 3 := rfl
  refine ⟨v,by omega,hg,hp,?_,Nat.mul_lt_mul_of_pos_left v.bounds.2.1 (by omega)⟩
  have h₁ := Nat.mul_le_mul_right (v.c^2) (by omega : 8*n+1 ≤ 3*d)
  have h₂ := Nat.mul_lt_mul_of_pos_right (by omega : 22*d < v.c) (by omega : 0 < v.c)
  have h₃ := congrArg (fun t => d*t) he
  grind

end Ward.Params

