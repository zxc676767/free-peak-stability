import BBYIntegrals
import BBYFit
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


theorem optimal (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) :
    Pays n s (a n s (-c)) (depth n s (-c)) := by
  have he := (support hn hs hc hb (a n s (-c)) (depth n s (-c))).2.mpr ⟨rfl,rfl⟩
  rw [centered hn hs hb,mul_zero,add_zero] at he
  exact pays hn hs (depth_pos hn hs (YJ.flip hc)) he (centered hn hs hb)

/-- Simultaneous equality for both one-sided volumes, using the ordinary
quantile on one cut and the optimal tent depth on the contact cut. -/
theorem choose (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ r>0, ∃ t>0,
      IntegrableOn (fun y => w n s y*plus n r t (T s y)⁻¹) (Ioi (0:ℝ)) ∧
      IntegrableOn (fun y => w n s y*minus n r t (T s y)⁻¹) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), w n s y*plus n r t (T s y)⁻¹) =
        FG.J n s 0 * IDE.score n s 0 1 1 / 2 ∧
      (∫ y in Ioi (0:ℝ), w n s y*minus n r t (T s y)⁻¹) =
        FG.J n s 0 * IDE.score n s 0 1 1 / 2 := by
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (le_refl (0:ℝ)) zero_le_one zero_le_one
  exact ⟨_,a_pos hs (YJ.flip hc),_,depth_pos hn hs (YJ.flip hc),optimal hn hs hc hb⟩

end Planar.BBY
