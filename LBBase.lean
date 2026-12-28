import JWProb
import FGExpansion

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR

abbrev E := Space 2
abbrev pos := JW.pos
abbrev unit := JW.unit
abbrev Face := Bool × Fin 2

def V₀ (u : ℝ) := (1+u)/2
def X (s : ℝ) := T s
def pdf (s t : ℝ) := Real.exp (-t)*T s t/FG.J 1 s 0
def charge (c x : ℝ) := |x| - c*x
def fee (s c d l : ℝ) := ∫ t, pdf s t*charge c (d-T s t*l) ∂pos
def Ordinary (s c β : ℝ) := ∀ d l, β*d ≤ fee s c d l

structure Ray (l : ℝ → ℝ) : Prop where
  slope : AntitoneOn (fun r => l r/r) (Ioc (0:ℝ) 1)
  integrable : Integrable l unit

def Wall (s c β : ℝ) := ∀ d l, Ray l → β*d ≤ ∫ r, fee s c d (l r) ∂unit

structure Prices (s c u H : ℝ) : Prop where
  top : Ordinary s c (-H)
  side : Ordinary s c (u*H)
  bottom : Wall s c (-(u^2*H))

/-- Ambient coordinates in the order vertical, horizontal. -/
def slice (u γ t : ℝ) : Set E :=
  {q | q 0 ∈ Icc 0 t ∧ q 1 ∈ Icc 0 (t+γ+(u-1)*q 0)}

def model (u γ η t : ℝ) : Set E := {q | 0≤t-γ*η ∧ q∈slice u γ (t-γ*η)}

def outer (u : ℝ) (i : Face) (z : E) :=
  if i.1 then ![z 0,z 1-(u-1)*z 0] i.2 else -z i.2

def base (i : Face) : ℝ := if i.1 then 1 else 0

def rate (u : ℝ) (i : Face) (η : ℝ) (z : E) :=
  (if i.1 then ![-η,1-η] i.2 else 0)-outer u i z

structure Bounded (u B η : ℝ) (z : E) : Prop where
  param : |η| ≤ B
  rates : ∀ j, |rate u j η z| ≤ B

def loss (s c u γ η : ℝ) (z : E) (F : Set E) (t : ℝ) (x : E) :=
  pdf s t * (T s t/γ) * charge c
    ((model u γ η (T s t)).indicator (fun _ => (1:ℝ)) (γ • z + T s t • x) -
    F.indicator (fun _ => (1:ℝ)) x)

def GlobalBound (s c u H : ℝ) : Prop :=
  ∀ B>0, ∀ a<u*H, ∀ᶠ γ in 𝓝[>] (0:ℝ),
    ∀ (η : ℝ) (z : E) (F : Set E), Bounded u B η z → PR.Solid F → 0∈F →
      Integrable (Function.uncurry (loss s c u γ η z F)) (pos.prod volume) →
      a ≤ ∫ t, (∫ x, loss s c u γ η z F t x) ∂pos

end Planar.LB
