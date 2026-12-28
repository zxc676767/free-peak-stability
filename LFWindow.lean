import LBBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def window (F : Set E) (p : ℝ → E) (L r : ℝ) :=
  Icc (-L) L ∩ {h | r • p h ∈ F}

def area (F : Set E) (p : ℝ → E) (L r : ℝ) :=
  volume.real (window F p L r)

def slope (F : Set E) (p : ℝ → E) (L γ r : ℝ) :=
  r * ((area F p L r-L)/γ)

theorem window_bound (F : Set E) (p : ℝ → E) (hL : 0 ≤ L) (r : ℝ) :
    |area F p L r-L| ≤ L := by
  have hi := measureReal_mono (μ:=volume) (show window F p L r ⊆ Icc (-L) L from inter_subset_left)
    isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ L - -L)] at hi
  have ha : 0 ≤ volume.real (window F p L r) := measureReal_nonneg
  unfold area
  rw [abs_le]
  constructor <;> linarith

theorem area_mono (hF : Convex ℝ F) (h₀ : 0 ∈ F) (p : ℝ → E) (L : ℝ) :
    AntitoneOn (area F p L) (Ioi 0) := by
  intro u hu v hv huv
  have hp : 0 < v := hv
  refine measureReal_mono ?_ (measure_ne_top_of_subset
    (show window F p L u ⊆ Icc (-L) L from inter_subset_left) isCompact_Icc.measure_lt_top.ne)
  rintro h ⟨hh,he⟩
  refine ⟨hh,?_⟩
  have hs := hF (show v • p h ∈ F from he) h₀ (div_pos (show 0<u from hu) hp).le
    (sub_nonneg.mpr ((div_le_one hp).mpr huv)) (by ring)
  simpa only [smul_zero,add_zero,smul_smul,div_mul_cancel₀ _ hp.ne'] using hs

theorem slope_bound (F : Set E) (p : ℝ → E) (hL : 0 ≤ L) (hg : 0 < γ) (hr : 0 ≤ r) :
    |slope F p L γ r| ≤ r * (L/γ) := by
  rw [slope,abs_mul,abs_div,abs_of_nonneg hr,abs_of_pos hg]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (window_bound _ _ hL _) hg.le) hr

theorem slope_ray (hF : Convex ℝ F) (h₀ : 0 ∈ F) (p : ℝ → E) (hL : 0 ≤ L) (hg : 0 < γ) :
    Ray (slope F p L γ) := by
  have h := area_mono hF h₀ p L
  constructor
  · intro u hu v hv huv
    dsimp only [slope]
    rw [mul_div_cancel_left₀ _ hu.1.ne',mul_div_cancel_left₀ _ hv.1.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub (h hu.1 hv.1 huv) le_rfl) hg.le
  let f := fun r => if 0 < r then area F p L r else 2*L
  have ha : Antitone f := by
    intro a b hab
    unfold f
    split_ifs with hb ha ha
    · exact h ha hb hab
    · linarith only [(abs_le.mp (window_bound F p hL b)).2]
    · exact False.elim (hb (ha.trans_le hab))
    · exact le_rfl
  have hm : AEMeasurable (area F p L) unit := by
    refine ha.measurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    exact if_pos hr.1
  refine (integrable_const (L/γ)).mono'
    ((aemeasurable_id.mul ((hm.sub aemeasurable_const).div_const γ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  rw [Real.norm_eq_abs]
  exact (slope_bound F p hL hg hr.1.le).trans
    (mul_le_of_le_one_left (by positivity) hr.2)

structure Strip (u : ℝ) (i : Face) (p : ℝ → E) (L ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  side : ρ ≤ L
  graph : ∀ h ∈ Icc (-L) L, outer u i (p h) = base i-h
  margin : ∀ h ∈ Icc (-L) L, ∀ j, j ≠ i → outer u j (p h) ≤ base j-ρ
  continuous : Continuous p


theorem base_nonneg (i : Face) : 0 ≤ base i := by unfold base; split <;> norm_num

end Planar.LB.Patch
