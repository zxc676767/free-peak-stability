import PXNormals
import LGGlobal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def model (A : Set KG.E) (γ η t : ℝ) : Set E :=
  {q | 0 ≤ t-γ*η ∧ LB.Patch.splitE q ∈ (t-γ*η) • A + PX.vertical γ}

def loss (s c : ℝ) (A : Set KG.E) (γ η : ℝ) (z : E) (F : Set E) (t : ℝ) (x : E) :=
  pdf s t * (T s t/γ) * charge c
    ((model A γ η (T s t)).indicator (fun _ => (1:ℝ)) (γ • z + T s t • x) -
    F.indicator (fun _ => (1:ℝ)) x)

def GlobalBound (s c : ℝ) (A : Set KG.E) (a : ℝ) : Prop :=
  ∀ B>0, ∀ b<a, ∀ᶠ γ in 𝓝[>] (0:ℝ),
    ∀ (η : ℝ) (z : E) (F : Set E), |η|≤B → |z 0|≤B → |z 1|≤B → PR.Solid F → 0∈F →
      Integrable (Function.uncurry (loss s c A γ η z F)) (pos.prod volume) →
      b ≤ ∫ t, (∫ x, loss s c A γ η z F t x) ∂pos

structure Anchored (S : KG.Profile A) : Prop where
  left : S.left=0
  base : ∀ t ∈ Icc (0:ℝ) 1, S.lo t=0
  vol : volume.real A=1

end Planar.XR
