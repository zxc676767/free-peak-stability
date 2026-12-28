import KMCharge
import KMWindow

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

theorem prod_domain : ∀ᵐ q ∂unit.prod pos, q ∈ (Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioi)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact ⟨hr,ht⟩

variable {A : ℝ × ℝ → ℝ}

def feeAt (A : ℝ × ℝ → ℝ) (γ : ℝ) (q : ℝ × ℝ) :=
  R 2 q.1 * (pdf 2 q.2 * charge (q.1*q.2/γ * A q))

theorem feeAt_int (ha : Measurable A) (hb : ∀ q, |A q| ≤ B) (hg : 0 < γ) :
    Integrable (feeAt A γ) (unit.prod pos) := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hi : Integrable (pdf 3) pos := pdf_int 3
  have hm : Measurable (feeAt A γ) := by
    unfold feeAt R pdf charge
    fun_prop
  refine (((R_int 2).mul_prod hi).mul_const (6*B/γ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [prod_domain] with q hq
  obtain ⟨hr,ht⟩ := hq
  change 0 < q.2 at ht
  have hp := hr.1
  have hn : 0 ≤ R 2 q.1 := by unfold R; positivity
  have hj := pdf_nn 2 ht.le
  rw [feeAt,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (mul_nonneg hj (charge_nn _)))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (charge_le _) hj) hn).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < q.1*q.2/γ by positivity)]
  have hk : q.1*q.2/γ * |A q| ≤ q.2/γ * B := by
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_of_le_one_left ht.le hr.2) hg.le)
      (hb q) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)) hj) hn).trans_eq ?_
  norm_num [pdf,Nat.factorial]
  ring

theorem total_charge {l : ℝ → ℝ} (h : Ray l) (d : ℝ) :
    let f := fun q : ℝ × ℝ => R 2 q.1 * (pdf 2 q.2 * charge (d-q.2*l q.1))
    Integrable f (unit.prod pos) ∧
    (∫ q, f q ∂unit.prod pos) = rayCost bias d l := by
  dsimp only
  have hi (i : ℕ) : Integrable (pdf i) pos := pdf_int i
  let g := fun q : ℝ × ℝ => R 2 q.1 * (d*pdf 2 q.2 - 3*l q.1*pdf 3 q.2)
  have hg : Integrable g (unit.prod pos) := by
    apply ((((R_int 2).mul_prod (hi 2)).const_mul d).sub
      ((h.integrable.mul_prod (hi 3)).const_mul 3)).congr
    filter_upwards with q
    dsimp [g]
    ring
  have hm : Integrable (fun q : ℝ × ℝ => R 2 q.1 * (pdf 2 q.2 * charge (d-q.2*l q.1)))
      (unit.prod pos) := by
    refine (hg.abs.sub (hg.const_mul bias)).congr ?_
    filter_upwards [prod_domain] with q hq
    obtain ⟨hr,ht⟩ := hq
    change 0 < q.2 at ht
    have hp := hr.1
    have hn : 0 ≤ R 2 q.1 := by unfold R; positivity
    dsimp [g]
    rw [weighted_id _ _ _ ht,abs_mul,abs_of_nonneg hn]
    ring
  refine ⟨hm,?_⟩
  rw [integral_prod _ hm]
  unfold rayCost
  apply integral_congr_ae
  filter_upwards with r
  rw [integral_const_mul,(weighted_price d (l r)).2]
end Planar.JW.Patch
