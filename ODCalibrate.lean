import ODParams
import ODGauge
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def Matches (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (P : ℕ → Space 2)
    (D : ℕ → Set (Space 2)) (l d : ℕ → ℝ) (a : ℝ) (j : ℕ) (g : Space 2 → ℝ) :=
  let τ := clockShift s u v F a j
  Law s g ∧ BL.mean g = Center.mu 2 s ∧ M g = M (F j)*Real.exp τ ∧
    (∀ y, -τ<y → HI.slice g (M (F j)) y=coneLayer (P j) (D j) (radiusAt s u v F l d j y)) ∧
    (∀ y, y< -τ → HI.slice g (M (F j)) y=∅)

theorem matched (hs : 0<1+((2:ℕ):ℝ)*s) (a : ℝ) (P : ℕ → Space 2)
    {D S : ℕ → Set (Space 2)} {j : ℕ} (hf : Law s (F j))
    (hd : 0<rate s F j) (hD : PR.Solid (D j)) (hz : 0∈D j)
    (hv : volume.real (D j)=(JGTV.scale s u v (F j))^2*volume.real (S j))
    (hx : 0<scalarCost s u v F a S j) :
    let X := scalarCost s u v F a S
    ∃ g, Matches s u v F P D (levelSlope (rate s F) X) (levelBias s u v F a X) a j g := by
  intro X
  let τ := clockShift s u v F a j
  let k := ratioAt X j
  have hk : 0<k := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have he : M (F j)*Real.exp τ*Real.exp (s*τ)^2*k^2*volume.real (D j)*BP.moment 2 (T s) 0=1 := by
    have hi : k^2*X j=1 := by
      rw [show k^2=1/X j from Real.sq_sqrt (one_div_pos.mpr hx).le,div_mul_cancel₀ _ hx.ne']
    rw [hv,← hi]
    unfold X scalarCost amount
    rw [exp_split,← scale_pow hf (by decide) u v]
    unfold τ
    ring
  obtain ⟨g,hg,hm,hM,h₁,h₂⟩ := gauge_fit hf hs hD hz (P j) hk he
  refine ⟨g,hg,hm,hM,?_,h₂⟩
  intro y hy
  rw [h₁ y hy]
  apply congrArg (coneLayer (P j) (D j))
  unfold radiusAt levelSlope levelBias k τ
  field_simp
  ring

end Planar.OD
