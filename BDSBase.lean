import ICZQuantile

noncomputable section
open scoped Classical
namespace Planar.BDS
open Ref YH ICZ

/-- Offset of the supporting plane before adjoining the origin. -/
def move (N : ℕ) (s c h r : ℝ) :=
  if 0≤r then r*a N s (-c)
  else if h=0 then r/T s (bStar N s c)
  else r*a N s c

def depth (h w : ℝ) := if h=0 then max (-w) 0 else 0

def fraction (N : ℕ) (h w A : ℝ) :=
  if w<0 ∧ h=0 then 1-(min 1 (max 0 (A/w)))^N else 0

/-- Excess of the input over the comparison, per unit projected area. -/
def plus (N : ℕ) (h w A : ℝ) :=
  max (A-w) 0 - depth h w*fraction N h w A/N

/-- Excess of the comparison over the input, per unit projected area. -/
def minus (N : ℕ) (h w A : ℝ) :=
  max (w-A) 0 + depth h w*(1-fraction N h w A)/N

end Planar.BDS
