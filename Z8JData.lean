import Mathlib.Data.Rat.Cast.Order

namespace Planar.Z8J

structure Data where
  e : ℕ
  T : ℚ
  B : ℚ
  d : ℚ
  v : ℚ
  s : ℚ
  F : ℚ

def partialLog (z : ℚ) : ℚ :=
  let w := z*z
  2*z*(45045+w*(15015+w*(9009+w*(6435+w*(5005+w*(4095+w*(3465+3003*w)))))))/45045

def logOK (p T : ℚ) (e : ℕ) : Bool :=
  let a := (1-p)*2^e
  decide (0 < a ∧ a ≤ 1 ∧
    (T ≤ p ∨ T ≤ (e:ℚ)*partialLog (1/3) + partialLog ((1-a)/(1+a))))

def frameOK (p P k K : ℚ) (w : Data) : Bool :=
  logOK p w.T w.e &&
  decide (0 ≤ k ∧ p ≤ w.T ∧ 0 ≤ w.B ∧ max (p^2+(1-p)^2) (P^2+(1-P)^2) ≤ w.B^2 ∧
    0 < w.d ∧ w.d^2 ≤ 1+K^2)

def posLimitOK (p T v : ℚ) : Bool :=
  decide (0 ≤ v ∧ (v=0 ∨ (0 < p ∧ 1 < T ∧ v^2*(1+2*(1-p)/p*(T/(T-1))^2) ≤ 1)))

def negLimitOK (p T v : ℚ) : Bool :=
  let t := (T-p)/(1-p)
  decide (0 ≤ v ∧ (3 ≤ v ∨ (0 < p ∧ ∀ i : Fin 6,
    let l := (i.val:ℚ)/6
    let m := ((i.val:ℚ)+1)/6
    t < m → (m-t)^2 ≤ v^2 * (t^2*(1-p)/p + 2*m*t + m^2*(p+l/3)/(1-p)))))

def marginOK (P k K d R F : ℚ) : Bool :=
  decide (min 1 (P+R*K/d)-F < 53/100*(11/36+5/6*k))

def posOK (phi : ℚ → ℚ → Bool) (p P k K : ℚ) (w : Data) : Bool :=
  frameOK p P k K w && posLimitOK p w.T w.v &&
  decide (0 ≤ w.s ∧ w.s^2 ≤ 1+k^2) && phi (k+w.v*w.s) w.F &&
  marginOK P k K w.d w.B w.F

def negCap (p T B u : ℚ) : ℚ := if 0 < u then min B ((1-p)*max 0 (1-T)/u) else B

def negOK (phi : ℚ → ℚ → Bool) (p P k K u U : ℚ) (w : Data) : Bool :=
  frameOK p P k K w && negLimitOK p w.T w.v &&
  (decide (w.v < u) || (decide (0 ≤ w.s ∧ 1+K^2 ≤ w.s^2) &&
   phi (k-min U w.v*w.s) w.F &&
   marginOK P k K w.d (negCap p w.T w.B u) w.F))

end Planar.Z8J
