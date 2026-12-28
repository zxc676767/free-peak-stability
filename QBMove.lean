import QBMoveNear
import QBMoveTrial
import LDField

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QB
open Dimension NP NJ BL OQ
variable {n : ℕ} {K A : Set (Space n)} {H : ℕ → Set (Space n)} {Z : ℕ → Space n}
  {d k : ℕ → ℝ} {x z : Space n} {β r : ℝ}

theorem profile_power (hA : PR.Solid A) (hz : 0∈interior A) (ω : Dir n) :
    (prof hA hz).r ω ^ n = OP.power A ω := by
  change (gauge (center A 0) ω.1)⁻¹ ^ n = _
  rw [OP.center_id]
  rfl

theorem limit_integrable (hk : PR.Solid K) (hz : 0∈interior K) (β : ℝ) (x : Space n) :
    Integrable (fun ω => (n:ℝ)*OP.power K ω*(β+nu K 0 ω x)) (σ n) := by
  have h := (LD.correction_int (prof hk hz) β x).const_mul (n:ℝ)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  change (n:ℝ)*LD.correction (prof hk hz) β x ω = (n:ℝ)*OP.power K ω*(β+nu K 0 ω x)
  rw [LD.correction,show Module.finrank ℝ (Space n)=n from finrank_euclideanSpace_fin,
    profile_power,nu,dif_pos (And.intro hk hz),add_comm β,mul_assoc]

/-- An L¹ expansion at a varying base body, with no smoothness assumption
    and no required rate of convergence of that body. -/
theorem power_limit (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : Near K H) (hv : ∀ j, PR.Solid (H j))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Tendsto (fun j => ∫ ω, |(OP.power (shell (H j) (Z j) (k j)) ω-OP.power (H j) ω)/d j -
      (n:ℝ)*OP.power K ω*(β+nu K 0 ω x)| ∂σ n) atTop (𝓝 0) := by
  obtain ⟨hs,hu,hi⟩ := shell_geometry hk hz hh hv hd hd' hκ ha hb
  let U := fun j => shell (H j) (Z j) (k j)
  let J := prof hk hz
  let G := fun j => if hj : 0∈interior (H j) then prof (hv j) hj else J
  let V := fun j => if hj : 0∈interior (U j) then prof (hu j) hj else J
  have hG : LD.closeTo J G := by
    refine Tendsto.congr' ?_ hh
    filter_upwards [hi] with j hj
    unfold G
    rw [dif_pos hj.1]
    change hausdorffDist K (H j) = hausdorffDist (center K 0) (center (H j) 0)
    rw [OP.center_id,OP.center_id]
  have hV : LD.closeTo J V := by
    refine Tendsto.congr' ?_ hs
    filter_upwards [hi] with j hj
    unfold V
    rw [dif_pos (show 0∈interior (U j) from hj.2)]
    change hausdorffDist K (U j) = hausdorffDist (center K 0) (center (U j) 0)
    rw [OP.center_id,OP.center_id]
  have ht : ∀ᶠ j in atTop, 0 ≤ 1+d j*((k j-1)/d j) ∧
      LD.Trial (G j) (V j) (d j) ((k j-1)/d j) ((d j)⁻¹ • Z j) := by
    filter_upwards [hi] with j hj
    constructor
    · rw [scale_identity (hd j)]
      exact (hκ j).le
    unfold G V LD.Trial
    rw [dif_pos hj.1,dif_pos (show 0∈interior (U j) from hj.2),scale_identity (hd j),
      smul_inv_smul₀ (hd j).ne']
    change center (U j) 0 = (fun y => Z j + k j • y) '' center (H j) 0
    rw [OP.center_id,OP.center_id]
    rfl
  refine (profile_limit hn hG hV hd ha hb ht).congr' ?_
  filter_upwards [hi] with j hj
  apply integral_congr_ae
  filter_upwards with ω
  unfold V G J
  rw [dif_pos hj.1,dif_pos (show 0∈interior (U j) from hj.2),
    profile_power,profile_power,profile_power,nu,dif_pos (And.intro hk hz)]

end Planar.QB
