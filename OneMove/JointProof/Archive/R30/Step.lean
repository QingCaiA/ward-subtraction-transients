import Wave

namespace Ward.Params
variable (w : Params)

def isNext (m a b c : Nat) : Prop :=
  m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ i, i < m → i = a ∨ i = b ∨ i = c

def step (f g h j : Nat → Nat) : Prop :=
  (∀ t, t < w.x →
    isNext (j t) (j (t+w.P-w.x)) (h (t+w.P-w.x)) (g (t+w.x))) ∧
  (∀ t, w.x ≤ t → t < w.P-w.x →
    isNext (j t) (h (t-w.x)) (g (t-w.x)) (g (t+w.x))) ∧
  (∀ t, w.P-w.x ≤ t → t < w.P →
    isNext (j t) (h (t-w.x)) (g (t-w.x)) (f (t+w.x-w.P)))

def emptyRow (_ : Nat) := 9

def past (j l : Nat) := if j < l then emptyRow else w.row (j-l)

theorem cuts :
    w.u + w.v = w.r ∧ w.u + w.gap = w.x ∧ (w.gap = 0 ∨ w.v = 0) := by
  unfold u v gap
  omega

end Ward.Params

