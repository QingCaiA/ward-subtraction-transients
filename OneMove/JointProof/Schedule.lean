import Sources
import Last
import PureGame
import BandResults

namespace Shift
open PureGame

def Schedule (g : Nat → Nat) (N p : Nat) :=
  Least g p ∧
  (∀ s d, FromAt g d s ↔ 0 < d ∧ p ∣ d ∧ N ≤ s) ∧
  0 < N ∧ g (N-1) = 6 ∧ ∀ d, 0 < d → p ∣ d → g (N-1+d) = 4

theorem schedule {T P : Nat → Prop} {m q p i : Nat} (src : Exact P q p)
    (h : Last T P m p i) : Schedule (game T P m) (13*i+9) (13*p) := by
  let g := game T P m
  obtain ⟨he,x,y⟩ := h
  have ht : Tail g (13*p) := ⟨he.1,13*i+9,he.2⟩
  have hd (d : Nat) (h : Tail g d) : 13*p ∣ d := by
    obtain ⟨r,rfl,hr,N,e⟩ := decode_tail (T:=T) (P:=P) (m:=m) h
    exact Nat.mul_dvd_mul_left _ ((src N r).mp ⟨hr,e⟩).2.2
  refine ⟨⟨ht,fun d t => Nat.le_of_dvd t.1 (hd d t)⟩,?_,by omega,?_,?_⟩
  · intro s d
    constructor
    · intro hh
      have a := common_cut ht hh
      refine ⟨hh.1,hd d ⟨hh.1,s,hh.2⟩,Nat.le_of_not_gt ?_⟩
      intro l
      have : game T P m (13*i+8+13*p) = game T P m (13*i+8) := a.2 _ (by omega)
      omega
    · rintro ⟨pos,dvd,le⟩
      exact every_multiple (p:=13*p) ⟨he.1,fun n hn => he.2 n (by omega)⟩ pos dvd
  · rwa [show 13*i+9-1=13*i+8 by omega]
  · rintro d pos ⟨t,rfl⟩
    cases t with
    | zero => simp at pos
    | succ t =>
      have := he.1
      rw [show 13*i+9-1+13*p*(t+1)=13*i+8+13*p+13*p*t by rw [Nat.mul_succ]; omega,
        repeat_at he (by omega) t,y]

theorem starts_tri {k : Nat} (hk : 4 ≤ k) : Starts (tri k) (2*k-1) := by
  unfold Starts Positive tri
  exact ⟨by intros; omega,.inl rfl,by intros; omega⟩

theorem starts_quad {k : Nat} (hk : 4 ≤ k) : Starts (quad k) (2*k-1) := by
  unfold Starts Positive quad tri
  exact ⟨by intros; omega,.inl (.inl rfl),by intros; omega⟩

theorem eight {k : Nat} (hk : 4 ≤ k) :
    Schedule (game (tri k) (loss (tri k)) (2*k-1)) (13*(6*k*k-2*k+3)-4) 26 := by
  let q := 6*k*k-8*k+3
  have big := Nat.mul_le_mul_left (6*k) hk
  have hq : 0 < q := by unfold q; omega
  have src : Exact (loss (tri k)) q 2 := tri_exact hk
  have he : FromAt (loss (tri k)) 2 q := (src q 2).mpr ⟨by decide +kernel,by omega,Nat.dvd_refl _⟩
  have hx : ¬ FromAt (loss (tri k)) 2 (q-1) := by
    intro a
    have := ((src _ _).mp a).2.1
    omega
  have ht := starts_tri hk
  have hl := aligned ht (P:=loss (tri k)) (lost (sg_spec ht.1)) he hq hx
    (M:=4*k+1) (.inr (.inr rfl)) (by omega)
    (by unfold tri; intros; omega) (by unfold tri; intros; omega)
  rw [show 13*(6*k*k-2*k+3)-4 = 13*(2*k-1+(q-1+(4*k+1)))+9 by unfold q; omega]
  exact schedule src hl

theorem nine {k : Nat} (hk : 4 ≤ k) :
    Schedule (game (quad k) (loss (quad k)) (2*k-1)) (13*(10*k+1)-30) (13*(6*k-2)) := by
  let a := 2*k-1
  have ha : 7 ≤ a := by unfold a; omega
  have src : Exact (loss (quad k)) (2*a+3) (3*a+1) := by
    rw [show 2*a+3=4*k+1 by unfold a; omega,show 3*a+1=6*k-2 by unfold a; omega]
    exact quad_exact hk
  have he : FromAt (loss (quad k)) (3*a+1) (2*a+3) :=
    (src _ _).mpr ⟨by omega,by omega,Nat.dvd_refl _⟩
  have hl := filled (T:=quad k) ha (by unfold quad tri a; intros; omega)
    (lost (sg_spec (starts_quad hk).1)) he
  rw [show 13*(10*k+1)-30 = 13*(a+(4*a+3))+9 by unfold a; omega,
    show 6*k-2=3*a+1 by unfold a; omega]
  exact schedule src hl

end Shift
