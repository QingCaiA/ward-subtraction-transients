import Data

namespace Ward.Params

variable (w : Params)

/-- Column t counts from the right, starting at zero. -/
def wave (t : Nat) := if t % (2*w.x) < w.x then 1 else 0
def L := w.k * (2*w.x)
def u := min w.x w.r
def v := w.r - w.x
def gap := w.x - w.r

def first (t : Nat) := if t < w.x then 1 else 0

def red (m t : Nat) := if t < m then w.wave t else if t < m+w.x then 2 else 0
def green (m t : Nat) := if t < w.x then 2 else if t < m+2*w.x then w.wave t else 1
def blue (m t : Nat) :=
  if t < w.x then 3 else if t < m+w.x then w.wave t else if t < m+2*w.x then 3
  else if t < m+3*w.x then 1 else 2

def A (t : Nat) :=
  if t < w.gap then 1 else if t < w.x then 2 else if t < w.L then w.wave t else 1
def B (t : Nat) :=
  if t < w.gap then 1 else if t < w.x-w.v then 2 else if t < w.x then 3
  else if t < w.L-w.x then w.wave t else if t < w.L-w.x+w.u then 3
  else if t < w.L then 0 else if t < w.L+w.u then 1 else 2
def fringe (label t : Nat) :=
  if t < w.gap then 1 else if t < w.x-w.v then label else w.wave t
def C (t : Nat) :=
  if w.L ≤ t ∧ t < w.L+w.u then 2 else w.fringe 3 t
def D (t : Nat) := w.fringe 3 t
def E (t : Nat) := w.fringe 2 t

def row (j t : Nat) :=
  if j = 0 then w.first t
  else if j < 3*w.k-2 then
    let m := (j/3) * (2*w.x)
    if j%3 = 0 then w.red m t else if j%3 = 1 then w.green m t else w.blue m t
  else if j = 3*w.k-2 then w.A t
  else if j = 3*w.k-1 then w.B t
  else if j = 3*w.k then w.C t
  else if j = 3*w.k+1 then w.D t
  else w.E t

def col (n : Nat) := w.P-1-n%w.P
def word (n : Nat) := w.row (n/w.P) (w.col n)
def tail (n : Nat) := w.E (w.col n)

end Ward.Params
