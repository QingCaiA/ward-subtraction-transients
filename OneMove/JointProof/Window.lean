import PureGame.Transfer

namespace Shift
open PureGame
open scoped Classical

def FromAt {α : Sort u} (f : Nat → α) (p N : Nat) :=
  0 < p ∧ ∀ i, N ≤ i → f (i+p) = f i

theorem repeat_at {α : Sort u} {f : Nat → α} {p N i : Nat}
    (h : FromAt f p N) (hi : N ≤ i) (t : Nat) : f (i+p*t) = f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h.2 _ (by omega), ih]

theorem common_cut {α : Sort u} {f : Nat → α} {p d N : Nat}
    (h : Tail f p) (hd : FromAt f d N) : FromAt f p N := by
  obtain ⟨pos,M,he⟩ := h
  refine ⟨pos, ?_⟩
  intro i hi
  have hl : M ≤ d*M := Nat.le_mul_of_pos_left M hd.1
  rw [← repeat_at hd (i:=i+p) (by omega) M, ← repeat_at hd hi M,
    show i+p+d*M = i+d*M+p by omega, he _ (by omega)]

theorem every_multiple {α : Sort u} {f : Nat → α} {p d N : Nat}
    (h : FromAt f p N) (hd : 0 < d) (dvd : p ∣ d) : FromAt f d N := by
  obtain ⟨t,rfl⟩ := dvd
  exact ⟨hd,fun _ hi => repeat_at h hi t⟩

variable {T P : Nat → Prop} {m i j q p M N : Nat}

def mark (T P : Nat → Prop) (m i : Nat) :=
  ¬ blue P m i ∧ Hit T (fun j => ¬ blue P m j) i

theorem state_two : state T P m i = 2 ↔ mark T P m i := by
  unfold state mark
  split <;> simp_all

theorem cell (T P : Nat → Prop) (m i r : Nat) (hr : r < 13) :
    game T P m (13*i+r) = word (state T P m i) r := by
  unfold game
  rw [show (13*i+r)/13 = i by omega, show (13*i+r)%13 = r by omega]

theorem col12 : game T P m (13*i+12) = 3 ↔ blue P m i := by
  rw [cell _ _ _ _ _ (by decide +kernel), ← isBlue (T:=T)]
  simp [word]

theorem col8 : game T P m (13*i+8) = 6 ↔ mark T P m i := by
  rw [cell _ _ _ _ _ (by decide +kernel), ← state_two]
  simp only [word]
  split
  · omega
  · split <;> omega

theorem two_tests (h : 0 < p) :
    FromAt (game T P m) (13*p) N ↔
      (∀ i, N ≤ 13*i+12 → blue P m (i+p) = blue P m i) ∧
      (∀ i, N ≤ 13*i+8 → mark T P m (i+p) = mark T P m i) := by
  constructor
  · intro he
    constructor
    · intro i hi
      apply propext
      rw [← col12 (T:=T), ← col12 (T:=T), show 13*(i+p)+12 = 13*i+12+13*p by omega,he.2 _ hi]
    · intro i hi
      apply propext
      rw [← col8, ← col8, show 13*(i+p)+8 = 13*i+8+13*p by omega,he.2 _ hi]
  · rintro ⟨hb,hm⟩
    refine ⟨by omega, ?_⟩
    intro n hn
    unfold game
    rw [show (n+13*p)/13 = n/13+p by omega, show (n+13*p)%13 = n%13 by omega]
    have b : state T P m (n/13+p) = 1 ↔ state T P m (n/13) = 1 := by
      rw [isBlue,isBlue,hb _ (by omega)]
    by_cases hr : n%13 ≤ 8
    · have w : state T P m (n/13+p) = 2 ↔ state T P m (n/13) = 2 := by
        rw [state_two,state_two,hm _ (by omega)]
      have h₁ := state_lt T P m (n/13+p)
      have h₂ := state_lt T P m (n/13)
      rw [show state T P m (n/13+p) = state T P m (n/13) by omega]
    · have tab : ∀ x y : Fin 3, ∀ r : Fin 13, 8 < r.val → (x.val = 1 ↔ y.val = 1) →
          word x.val r.val = word y.val r.val := by decide +kernel
      exact tab ⟨_,state_lt T P m (n/13+p)⟩ ⟨_,state_lt T P m (n/13)⟩
        ⟨n%13,by omega⟩ (by change 8 < n%13; omega) b

theorem blue_stable (he : FromAt P p q) (hi : m+q ≤ i) :
    blue P m (i+p) = blue P m i := by
  unfold blue
  rw [show i+p-m=i-m+p by omega, he.2 _ (by omega)]
  simp [show m ≤ i by omega, show m ≤ i+p by omega]

theorem mark_stable (he : FromAt P p q) (hb : ∀ t, T t → t ≤ M) (hi : m+q+M ≤ i) :
    mark T P m (i+p) = mark T P m i := by
  unfold mark
  rw [blue_stable he (by omega : m+q ≤ i)]
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,ht,_,b⟩
    have := hb _ ht
    rw [show i+p-t=i-t+p by omega, blue_stable he (by omega : m+q ≤ i-t)] at b
    exact ⟨t,ht,by omega,b⟩
  · rintro ⟨t,ht,_,b⟩
    have := hb _ ht
    refine ⟨t,ht,by omega,?_⟩
    change ¬ blue P m (i+p-t)
    rwa [show i+p-t=i-t+p by omega, blue_stable he (by omega : m+q ≤ i-t)]

theorem finite_test (he : FromAt P p q) (hb : ∀ t, T t → t ≤ M) :
    FromAt (game T P m) (13*p) N ↔
      (∀ i, i < m+q → N ≤ 13*i+12 → blue P m (i+p) = blue P m i) ∧
      (∀ i, i < m+q+M → N ≤ 13*i+8 → mark T P m (i+p) = mark T P m i) := by
  rw [two_tests he.1]
  constructor
  · exact fun ⟨b,w⟩ => ⟨fun i _ => b i,fun i _ => w i⟩
  · rintro ⟨b,w⟩
    constructor
    · intro i hi
      exact if l : i < m+q then b i l hi else blue_stable he (by omega)
    · intro i hi
      exact if l : i < m+q+M then w i l hi else mark_stable he hb (by omega)

theorem previous {α : Sort u} {f : Nat → α} (he : FromAt f p q) (hq : 0 < q)
    (hx : ¬ FromAt f p (q-1)) : f (q-1+p) ≠ f (q-1) := by
  intro h
  apply hx
  refine ⟨he.1,fun n hn => ?_⟩
  by_cases a : n = q-1
  · rwa [a]
  exact he.2 _ (by omega)

/-- When q is a positive sharp source start only M rows need to be tested. -/
theorem window (he : FromAt P p q) (hq : 0 < q) (hx : ¬ FromAt P p (q-1))
    (hb : ∀ t, T t → t ≤ M) :
    FromAt (game T P m) (13*p) N ↔
      13*(m+q) ≤ N ∧
      (∀ i, m+q ≤ i → i < m+q+M → N ≤ 13*i+8 → mark T P m (i+p) = mark T P m i) := by
  rw [finite_test he hb]
  constructor
  · rintro ⟨b,w⟩
    refine ⟨?_,fun i _ => w i⟩
    apply Nat.le_of_not_gt
    intro h
    have e := b (m+q-1) (by omega) (by omega)
    apply previous he hq hx
    unfold blue at e
    simp only [show m+q-1+p-m = q-1+p by omega, show m+q-1-m = q-1 by omega,
      show m ≤ m+q-1+p by omega,show m ≤ m+q-1 by omega,true_and] at e
    exact e
  · rintro ⟨lo,w⟩
    exact ⟨fun i hi hn => by omega,fun i hi hn => w i (by omega) hi hn⟩

end Shift
