import OPNormal
import OPMeasure
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

theorem sphere_touch (hk : PR.Solid K) (h₀ : 0∈interior K) :
    ∀ᵐ ω ∂σ n, Touch K ω.1 (nu K 0 ω) := by
  filter_upwards [unique_nu hk h₀] with ω hω
  simpa only [one_smul] using (hω 1 zero_lt_one).1

theorem sphere_loss (h : Pair A B C) :
    Integrable (fun ω : Dir n => loss A B C ω.1) (σ n) := by
  have hg {K : Set (Space n)} (hk : PR.Solid K) (h₀ : 0∈interior K) :
      Continuous (fun ω : Dir n => gauge K ω.1) :=
    (continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp h₀)).comp continuous_subtype_val
  have hu {K : Set (Space n)} (hk : PR.Solid K) (h₀ : 0∈interior K) :
      Continuous (fun ω : Dir n => reach K ω.1) :=
    (hg hk h₀).inv₀ fun ω => (gauge_good hk h₀ (dir_nz ω)).ne'
  have hc : Continuous (fun ω : Dir n => loss A B C ω.1) :=
    continuous_const.sub (((hu h.a h.a0).add (hu h.b h.b0)).mul (hg h.c h.c0))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sphere_speed (h : Pair A B C) (hδ : 0<δ) :
    Integrable (fun ω => (supVal A (nu C 0 ω)-1)/δ) (σ n) := by
  have hf : AEMeasurable (fun ω => (supVal A (nu C 0 ω)-1)/δ) (σ n) :=
    (((sup_cont h.a.compact).measurable.comp_aemeasurable
      (meas_nu h.c h.c0)).sub aemeasurable_const).div_const _
  refine (integrable_const (1/δ)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [sphere_touch h.c h.c0] with ω hx
  have h₁ := sup_mem h.a (interior_subset h.a0) (nu C 0 ω)
  have h₂ := sup_mem h.b (interior_subset h.b0) (nu C 0 ω)
  have he := sup_midpoint h.a h.b h.c h.mid (nu C 0 ω)
  rw [hx.support] at he
  rw [map_zero] at h₁ h₂
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,he]

theorem sphere_target (hk : PR.Solid K) (h₀ : 0∈interior K) (W : Edge n) :
    Integrable (fun ω => nu K 0 ω (W ω)) (σ n) := by
  obtain ⟨a,ha,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h₀)
  have hf := eval_meas (meas_nu hk h₀) ((Lp.stronglyMeasurable W).measurable.aemeasurable)
  refine (((Lp.memLp W).integrable (by norm_num)).norm.const_mul (2/a)).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [sphere_touch hk h₀] with ω hω
  exact ((nu K 0 ω).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (contact_norm hk ha hb hω) (norm_nonneg _))

variable [Nontrivial (Space n)]
theorem loss_lift {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : (volume.restrict S).map dir ≤ c • σ n) (hp : Pair A B C)
    (he : (∫ ω : Dir n, loss A B C ω.1 ∂σ n) ≤ D*δ^2) :
    (∫ x in S, loss A B C x) ≤ c.toReal*D*δ^2 := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he ENNReal.toReal_nonneg)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (lift_le hc h (sphere_loss hp)
    ((sphere_touch hp.c hp.c0).mono fun _ ht => loss_pos hp ht))
  apply ae_restrict_of_ae
  apply through
  filter_upwards with ω t ht
  rw [dir_smul ω ht,loss_hom _ _ _ _ ht]

end Planar.OP
