import First
import Schedule

namespace Shift
open PureGame

def cardMax (S : Nat → Prop) (n M : Nat) :=
  Positive S ∧ S M ∧ (∀ s, S s → s ≤ M) ∧
  ∃ l : List Nat, l.Nodup ∧ l.length = n ∧ ∀ s, S s ↔ s ∈ l

def rules8 (k : Nat) := liftMoves (tri k)
def rules9 (k : Nat) := liftMoves (quad k)

theorem layout {k : Nat} (hk : 4 ≤ k) :
    cardMax (rules8 k) 8 (52*k+9) ∧ cardMax (rules9 k) 9 (52*k+9) ∧
    ¬ rules8 k (52*k-4) ∧ (∀ s, rules9 k s ↔ rules8 k s ∨ s = 52*k-4) := by
  have e8 (s : Nat) : rules8 k s ↔ s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 8 ∨ s = 10 ∨
      s = 26*k-17 ∨ s = 52*k-17 ∨ s = 52*k+9 := by
    unfold rules8 liftMoves tri
    simp only [or_and_right,exists_or,exists_eq_left]
    omega
  have e9 (s : Nat) : rules9 k s ↔ rules8 k s ∨ s = 52*k-4 := by
    unfold rules9 rules8 liftMoves quad
    simp only [or_and_right,exists_or,exists_eq_left]
    rw [show 13*(4*k)-4 = 52*k-4 by omega]
    simp only [or_assoc]
  refine ⟨⟨lift_positive (starts_tri hk).1,(e8 _).mpr (by omega),
    fun s h => by have := (e8 s).mp h; omega,
    [2,3,5,8,10,26*k-17,52*k-17,52*k+9],?_,rfl,?_⟩,
    ⟨lift_positive (starts_quad hk).1,(e9 _).mpr (.inl ((e8 _).mpr (by omega))),
    fun s h => by rw [e9,e8] at h; omega,
    [2,3,5,8,10,26*k-17,52*k-17,52*k-4,52*k+9],?_,rfl,?_⟩,
    fun h => by rw [e8] at h; omega,e9⟩
  · simp; omega
  · intro s; rw [e8]; simp
  · simp; omega
  · intro s; rw [e9,e8]; simp; omega

def Normal (S : Nat → Prop) (g : Nat → Nat) :=
  IsSG S g ∧ Ward.sg S = g ∧ Band.sg S = g ∧ (∀ f, IsSG S f → f = g) ∧
  g 0 = 0 ∧ IsLoss S (fun n => g n = 0) ∧ (∀ n, g n ≤ 6) ∧
  (∀ n, g n = 0 ↔ n%13 = 0 ∨ n%13 = 1 ∨ n%13 = 7) ∧
  Pure (fun n => g n = 0) 13 ∧ Least (fun n => g n = 0) 13

theorem normal_game {T : Nat → Prop} {m : Nat} (ht : Starts T m) :
    Normal (liftMoves T) (game T (loss T) m) := by
  have hg := transfer ht (P:=loss T) (lost (sg_spec ht.1))
  have hs := lift_positive ht.1
  obtain ⟨x,y⟩ := (same_mex hs _).mp hg
  refine ⟨hg,x,y,fun _ hf => PureGame.unique hs hf hg,zero_heap hs hg,lost hg,
    game_bound _ _ _,?_,?_,?_⟩
  · intro n
    exact Iff.of_eq (congrFun (game_zero T (loss T) m) n)
  · rw [game_zero]; exact pure_profile
  · rw [game_zero]; exact least_profile

/-- One statement, with the actual two normal-play recursions. -/
theorem joint (k : Nat) (hk : 4 ≤ k) :
    cardMax (rules8 k) 8 (52*k+9) ∧ cardMax (rules9 k) 9 (52*k+9) ∧
    ¬ rules8 k (52*k-4) ∧ (∀ s, rules9 k s ↔ rules8 k s ∨ s = 52*k-4) ∧
    Exact (loss (tri k)) (6*k*k-8*k+3) 2 ∧ Exact (loss (quad k)) (4*k+1) (6*k-2) ∧
    Normal (rules8 k) (Ward.sg (rules8 k)) ∧ Normal (rules9 k) (Ward.sg (rules9 k)) ∧
    (∀ n, Ward.sg (rules8 k) n = 0 ↔ Ward.sg (rules9 k) n = 0) ∧
    Schedule (Ward.sg (rules8 k)) (13*(6*k*k-2*k+3)-4) 26 ∧
    Schedule (Ward.sg (rules9 k)) (13*(10*k+1)-30) (13*(6*k-2)) ∧
    (∀ n, n < 130*k-33 → Ward.sg (rules8 k) n = Ward.sg (rules9 k) n) ∧
    Ward.sg (rules8 k) (130*k-33) = 4 ∧ Ward.sg (rules9 k) (130*k-33) = 5 := by
  obtain ⟨c,d,h,e⟩ := layout hk
  have u := normal_game (starts_tri hk)
  have v := normal_game (starts_quad hk)
  refine ⟨c,d,h,e,tri_exact hk,quad_exact hk,?_⟩
  unfold rules8 rules9
  rw [u.2.1,v.2.1]
  refine ⟨u,v,?_,eight hk,nine hk,first_difference hk⟩
  intro n
  exact Iff.of_eq ((congrFun (game_zero _ _ _) n).trans (congrFun (game_zero _ _ _) n).symm)

end Shift
