import Window
import Nine

namespace Shift
open PureGame

variable {T P : Nat → Prop} {m j q p M : Nat}

theorem mixed (hp : IsLoss T P) (u v : Nat)
    (hu : T u) (hv : T v) (lu : u ≤ j) (lv : v ≤ j)
    (x : P (j-u)) (y : ¬ P (j-v)) : mark T P m (m+j) := by
  have nw : ¬ P j := fun h => (hp j).mp h ⟨u,hu,lu,x⟩
  refine ⟨fun h => nw (by simpa using h.2), v,hv,by omega,?_⟩
  rintro ⟨_,h⟩
  exact y (by rwa [show j-v=m+j-v-m by omega])

theorem unmarked (hb : ∀ t, T t → t ≤ j) (hall : ∀ t, T t → P (j-t)) :
    ¬ mark T P m (m+j) := by
  rintro ⟨_,t,ht,_,b⟩
  have := hb t ht
  exact b ⟨by omega,by rw [show m+j-t-m=j-t by omega]; exact hall t ht⟩

/-- One winning predecessor already in the periodic tail masks every
    other predecessor, including those that have not yet stabilized. -/
theorem masked (he : FromAt P p q) (hj : m+q ≤ j)
    (t : Nat) (ht : T t) (hl : m+q+t ≤ j) (hw : ¬ P (j-t-m)) :
    mark T P m (j+p) = mark T P m j := by
  have w : ¬ blue P m (j-t) := fun h => hw h.2
  have r : ¬ blue P m (j+p-t) := by
    rwa [show j+p-t = j-t+p by omega, blue_stable he (by omega : m+q ≤ j-t)]
  unfold mark
  rw [blue_stable he hj]
  have a : Hit T (fun n => ¬ blue P m n) (j+p) := ⟨t,ht,by omega,r⟩
  have b : Hit T (fun n => ¬ blue P m n) j := ⟨t,ht,by omega,w⟩
  simp only [a,b]

/-- Last row certificate. The two witnesses are SG 6 and 4 in column 8. -/
def Last (T P : Nat → Prop) (m p i : Nat) :=
  FromAt (game T P m) (13*p) (13*i+9) ∧
  game T P m (13*i+8) = 6 ∧ game T P m (13*i+8+13*p) = 4

theorem last_row {i : Nat} (he : FromAt P p q) (hb : ∀ t, T t → t ≤ M)
    (hi : m+q ≤ i) (x : mark T P m i) (y : ¬ mark T P m (i+p))
    (rest : ∀ r, i < r → r < m+q+M → mark T P m (r+p) = mark T P m r) :
    Last T P m p i := by
  refine ⟨(two_tests he.1).mpr ⟨fun _ hn => blue_stable he (by omega), ?_⟩,col8.mpr x,?_⟩
  · intro r hr
    by_cases a : r < m+q+M
    · exact rest r (by omega) a
    exact mark_stable he hb (by omega)
  · have h1 : state T P m (i+p) ≠ 1 := by rw [ne_eq,isBlue,blue_stable he hi]; exact x.1
    have h2 : state T P m (i+p) ≠ 2 := fun h => y (state_two.mp h)
    rw [show 13*i+8+13*p = 13*(i+p)+8 by omega, cell _ _ _ _ _ (by decide +kernel)]
    have := state_lt T P m (i+p)
    rw [show state T P m (i+p) = 0 by omega]
    rfl

/-- Sharp upper endpoint when all moves are congruent modulo the source period. -/
theorem aligned (ht : Starts T m) (hp : IsLoss T P)
    (he : FromAt P p q) (hq : 0 < q) (hx : ¬ FromAt P p (q-1))
    (hM : T M) (hm : m < M) (hb : ∀ t, T t → t ≤ M)
    (hc : ∀ t, T t → p ∣ M-t) : Last T P m p (m+(q-1+M)) := by
  let j := q-1+M
  have hj : q ≤ j := by unfold j; omega
  have hd := previous he hq hx
  have flat (t : Nat) (h : T t) : P (j+p-t) = P (q-1+p) := by
    have := hb t h
    have pos := he.1
    obtain ⟨r,hr⟩ := hc t h
    rw [show j+p-t=q-1+p+p*r by unfold j; omega]
    exact repeat_at he (by omega) r
  have next : P (q-1+p) := by
    apply Classical.byContradiction
    intro hn
    have prev : P (q-1) := Classical.byContradiction fun h => hd (propext ⟨fun x => (hn x).elim,fun x => (h x).elim⟩)
    have atj : P (j+p) := by
      apply (hp _).mpr
      rintro ⟨t,h,_,a⟩
      exact hn ((flat t h).mp a)
    rw [he.2 _ hj] at atj
    exact (hp j).mp atj ⟨M,hM,by unfold j; omega,by simpa [j] using prev⟩
  have prev : ¬ P (q-1) := fun h => hd (propext ⟨fun _ => h,fun _ => next⟩)
  have at_m : P (j-m) := by
    have h := (flat m ht.2.1).mpr next
    rwa [show j+p-m=j-m+p by unfold j; omega, he.2 _ (by unfold j; omega)] at h
  change Last T P m p (m+j)
  refine last_row he hb (by omega) ?_ ?_ (by unfold j; intros; omega)
  · exact mixed hp m M ht.2.1 hM (by omega) (by unfold j; omega) at_m (by simpa [j] using prev)
  · rw [Nat.add_assoc]
    exact unmarked (fun t h => by have := hb t h; unfold j; omega) (fun t h => (flat t h).mpr next)

theorem filled {a : Nat} (ha : 7 ≤ a)
    (ht : ∀ t, T t ↔ t = a ∨ t = 2*a+1 ∨ t = 2*a+2 ∨ t = 2*a+3)
    (hp : IsLoss T P) (he : FromAt P (3*a+1) (2*a+3)) :
    Last T P a (3*a+1) (a+(4*a+3)) := by
  obtain ⟨h3,_,h1,_,x,y,z,c,d⟩ := nine_direct ha ht hp
  have hb : ∀ t, T t → t ≤ 2*a+3 := fun t h => by have := (ht t).mp h; omega
  refine last_row he hb (by omega) ?_ ?_ ?_
  · refine mixed hp a (2*a+2) ((ht _).mpr (by omega)) ((ht _).mpr (by omega))
      (by omega) (by omega) ?_ ?_
    · rwa [show 4*a+3-a = 3*a+3 by omega]
    · rwa [show 4*a+3-(2*a+2) = 2*a+1 by omega]
  · rw [Nat.add_assoc]
    apply unmarked (fun t h => by have := hb _ h; omega)
    intro t h
    rcases (ht t).mp h with e|e|e|e
    · rwa [show 4*a+3+(3*a+1)-t = 3*a+3+(3*a+1) by omega, he.2 _ (by omega)]
    · rwa [show 4*a+3+(3*a+1)-t = 5*a+3 by omega]
    · rwa [show 4*a+3+(3*a+1)-t = 5*a+2 by omega]
    · rwa [show 4*a+3+(3*a+1)-t = 5*a+1 by omega]
  · intro r lo hi
    apply masked he (by omega) (2*a+1) ((ht _).mpr (by omega)) (by omega)
    rcases (by omega : r-(2*a+1)-a = 2*a+3 ∨ r-(2*a+1)-a = 2*a+4) with e|e
    · rwa [e]
    · rwa [e]

end Shift
