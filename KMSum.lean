import KPRegion

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ B γ η : ℝ} {z : E}

def priceAt (i : Face) := if i.1 then ![Z1,Y,X] i.2 else ![Z0,Y0,X] i.2
def reduce (i : Face) (a : ℝ) := if i.1 then 1 else a/(2*(1-a))
def coef (i : Face) (α δ : ℝ) := reduce i (α-6*δ) * (volume.real (region i α δ)/(2*δ))

theorem prices_ok (j : Fin 3) : Regular (priceAt (true,j)) ∧ Price (priceAt (false,j)) := by
  fin_cases j
  · exact ⟨upper_prices.2.2,lower_prices.2.2⟩
  · exact ⟨upper_prices.2.1,lower_prices.2.1⟩
  exact ⟨upper_prices.1,lower_prices.1⟩

theorem coef_pos (hd : 0 < δ) (ha : 0 < α-6*δ) (hb : α < 1) (i : Face) :
    0 ≤ coef i α δ := by
  refine mul_nonneg ?_ (div_nonneg measureReal_nonneg (by positivity : 0≤2*δ))
  unfold reduce
  split
  · norm_num
  exact div_nonneg ha.le (by linarith only [hd,hb])

end Planar.JW.Patch
