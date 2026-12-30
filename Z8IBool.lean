import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
namespace Planar.Z8I

def oddprod : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(n+1)+1)*oddprod n

def den (n : ℕ) : ℕ := 4000*32000000^n*n.factorial*oddprod n

def num (j : ℤ) : ℕ → ℤ
  | 0 => j
  | n+1 => num j n*(32000000*(n+1)*(2*(n+1)+1)) +
    (-1:ℤ)^(n+1)*j^(2*(n+1)+1)*oddprod n

def order (j : ℤ) : ℕ := if j < 0 then 34 else 35

def phiOK (j F : ℤ) : Bool :=
  let d := den (order j)
  let u := num j (order j)
  decide ((F-50000000)*d ≤ 39894000*u) && decide ((F-50000000)*d ≤ 39895000*u)

def phiCheck (x F : ℚ) : Bool := phiOK ⌊x*4000⌋ ⌈F*10^8⌉

end Planar.Z8I