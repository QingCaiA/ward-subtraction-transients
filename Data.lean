import Std

namespace Ward

structure Params where
  P : Nat
  x : Nat
  k : Nat
  r : Nat
  hx : 0 < x
  hp : 4*x < P
  hk : 2 ≤ k
  hr : r < 2*x
  eq : P = k*(2*x) + r

namespace Params
variable (w : Params)

def a := w.P - w.x
def b := 2*w.P - w.x
def c := 2*w.P + w.x
def moves (d : Nat) := d = w.a ∨ d = w.b ∨ d = w.c
def period := if w.r = 0 then 2*w.x else w.P
def qG := if w.r = 0 then (3*w.k-3)*w.P + 2*w.x
  else (3*w.k+2)*w.P - (w.x-w.r)
def qO := if w.r = 0 then (3*w.k-4)*w.P + 3*w.x
  else (3*w.k-1)*w.P + w.x + w.r

end Params
end Ward
