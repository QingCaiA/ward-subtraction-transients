import Compare
import PureGame.Transfer

/- Specialize the two source games. All three APIs index the empty heap by 0. -/
namespace Shift

open PureGame

def tri (k s : Nat) := s = 2*k-1 ∨ s = 4*k-1 ∨ s = 4*k+1

def quad (k s : Nat) := tri k s ∨ s = 4*k

def loss (T : Nat → Prop) (n : Nat) := Ward.sg T n = 0

def Exact (P : Nat → Prop) (q p : Nat) :=
  ∀ N d : Nat, (0 < d ∧ ∀ n, N ≤ n → P (n+d) = P n) ↔ 0 < d ∧ q ≤ N ∧ p ∣ d

/-- The no-overshoot mex specification, at the same heap n. -/
theorem sg_spec {T : Nat → Prop} (h : Positive T) : IsSG T (Ward.sg T) := by
  intro n
  obtain ⟨exc,cov⟩ := (Ward.sgAux T n).2
  constructor
  · intro d hd le e
    exact exc ⟨d,hd,⟨h _ hd,le⟩,e⟩
  · intro v hv
    obtain ⟨d,hd,lim,e⟩ := cov v hv
    exact ⟨d,hd,lim.2,e⟩

theorem lost {T : Nat → Prop} {g : Nat → Nat} (h : IsSG T g) :
    IsLoss T (fun n => g n = 0) := by
  intro n
  constructor
  · rintro hn ⟨d,hd,le,he⟩
    exact (h n).1 d hd le (he.trans hn.symm)
  · intro no
    exact Nat.eq_zero_of_not_pos fun hn => no ((h n).2 0 hn)

theorem same_mex {T : Nat → Prop} (h : Positive T) (g : Nat → Nat) :
    IsSG T g ↔ Ward.sg T = g ∧ Band.sg T = g := by
  rw [← Ward.Params.legacy_sg T h]
  constructor
  · intro hg
    have e := PureGame.unique h (sg_spec h) hg
    exact ⟨e,e⟩
  · rintro ⟨rfl,_⟩
    exact sg_spec h

theorem zero_heap {T : Nat → Prop} {g : Nat → Nat} (h : Positive T) (hg : IsSG T g) :
    g 0 = 0 := by
  apply (lost hg 0).mpr
  rintro ⟨d,hd,le,_⟩
  have := h d hd
  omega

def params (k : Nat) (hk : 4 ≤ k) : Ward.Params where
  P := 2*k
  x := 1
  k := k
  r := 0
  hx := by decide +kernel
  hp := by omega
  hk := by omega
  hr := by decide +kernel
  eq := by omega

theorem tri_moves {k : Nat} (hk : 4 ≤ k) : tri k = (params k hk).moves := by
  funext s
  apply propext
  unfold tri Ward.Params.moves Ward.Params.a Ward.Params.b Ward.Params.c
  change _ ↔ s = 2*k-1 ∨ s = 2*(2*k)-1 ∨ s = 2*(2*k)+1
  omega

theorem quad_moves {k : Nat} (hk : 4 ≤ k) : quad k = (params k hk).interval := by
  funext s
  apply propext
  unfold quad tri Ward.Params.interval Ward.Params.a Ward.Params.b Ward.Params.c
  change _ ↔ s = 2*k-1 ∨ 2*(2*k)-1 ≤ s ∧ s ≤ 2*(2*k)+1
  omega

theorem tri_exact {k : Nat} (hk : 4 ≤ k) : Exact (loss (tri k)) (6*k*k-8*k+3) 2 := by
  have start : (params k hk).qO = 6*k*k-8*k+3 := by
    change (3*k-4)*(2*k)+3 = _
    rw [Nat.sub_mul, show 3*k*(2*k) = 6*k*k by
      change 3*k*(2*k) = 3*2*k*k
      ac_rfl]
    omega
  rw [tri_moves hk, ← start]
  intro N d
  simp only [loss, eq_iff_iff]
  exact (params k hk).outcome_period_iff N d

theorem quad_exact {k : Nat} (hk : 4 ≤ k) : Exact (loss (quad k)) (4*k+1) (6*k-2) := by
  have period : (params k hk).band18.period = 6*k-2 := by
    rw [(params k hk).interval_data.1]
    change (if 2*k < 6*1 then 4*(2*k) else if 2*k = 6*1 then 8*1 else 3*(2*k)-2*1) = _
    split <;> (try split) <;> omega
  have start : (params k hk).band18.outcomeStart = 4*k+1 := by
    rw [(params k hk).interval_data.2.1]
    change 2*(2*k)-1 + min (2*1) (2*k-4*1) = _
    omega
  rw [quad_moves hk, ← start, ← period]
  intro N d
  simp only [loss, eq_iff_iff]
  exact ((params k hk).interval_periods N d).2.2

end Shift
