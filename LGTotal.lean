import LGPay
import LGZones

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def score (u H η : ℝ) (z : E) (δ φ : ℝ) :=
  (1-δ)*(-(u^2*H)*rate u (false,0) η z - φ) +
  (1-δ-δ)*(u*H*rate u (false,1) η z - φ) +
  ((u-δ-δ)*(-H*rate u (true,0) η z - φ) +
  (1-δ-δ)*(u*H*rate u (true,1) η z - φ))

theorem total (hF : PR.Solid F) (h₀ : 0 ∈ F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (h1 : γ ≤ 1) (hc : c ∈ Icc (-1:ℝ) 1) (M : Bounded u B η z) (hB : 0 < B)
    (hp : Prices s c u H) (S : Fine u δ L) (hi : Integrable (profile s c u γ η z F)) :
    score u H η z δ (tax s B L γ) ≤ ∫ x, profile s c u γ η z F x := by
  let G := profile s c u γ η z F
  have hn (x : E) : 0 ≤ G x := (profile_bounds hF.compact hs hg hc u η z x).1
  have hu : δ ≤ u-δ := by linarith [S.taper,S.posD]
  have hv : δ ≤ 1-δ := by linarith [S.small,S.posD]
  have ht := zones u δ hi hn
  simp only [Face,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two] at ht
  rw [add_comm] at ht
  refine le_trans ?_ ht
  unfold score
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · exact wall_pay hF h₀ hs hg h1 hc M hB hp.bottom S (zone_meas u δ (false,0))
      (fun _ hr _ hy => S.low_zone hr hy) hi
  · exact rows (L:=L) true hi hn (zone_meas u δ (false,1)) (fun _ => id)
      (fun _ => MeasurePreserving.id _) (fun _ hq _ hy => S.left_zone hq hy)
      hv (fun _ hq => regular_pay hF.compact hs hg hc M hB hp.side (S.on_left hq))
  · exact rows (L:=L) false hi hn (zone_meas u δ (true,0)) (fun _ h => 1-h)
      (fun _ => reflect 1) (fun x _ _ hy => S.top_zone x hy)
      hu (fun _ hq => regular_pay hF.compact hs hg hc M hB hp.top (S.on_top hq))
  · exact rows (L:=L) true hi hn (zone_meas u δ (true,1)) (fun q h => 1+(u-1)*q-h)
      (fun q => reflect _) (fun _ hq _ hy => S.right_zone hq hy)
      hv (fun _ hq => regular_pay hF.compact hs hg hc M hB hp.side (S.on_right hq))
end Planar.LB.Patch
