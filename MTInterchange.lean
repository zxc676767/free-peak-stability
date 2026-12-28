import MTRepresent
import MKCount

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

variable {α β : ℝ} {a : ℝ → ℝ}

def Parts (I : Set ℝ) (R : ℝ → ℝ) (α β : ℝ) (a : ℝ → ℝ) :=
  ∀ t ∈ I, IntegrableOn (fun u => min t (a u)) (Ioi 0) ∧
    R t = α + β*t + ∫ u in Ioi (0:ℝ), min t (a u)

set_option maxHeartbeats 600000 in
theorem parts_swap (hd : Dom I) (hr : Adm I R)
    (hg : ContinuousOn g I) (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : Measurable a) (ha' : ∀ u, 0 ≤ a u)
    (he : Parts I R α β a) :
    IntegrableOn (fun u => H I g (a u)) (Ioi 0) ∧
    (∫ t in I,g t * R t) = α * (∫ t in I, g t) + β * (∫ t in I,g t*t) +
      ∫ u in Ioi (0:ℝ), H I g (a u) := by
  let μ := volume.restrict I
  let ν := volume.restrict (Ioi (0:ℝ))
  have hm := hd.isOpen.measurableSet
  have h₀ : IntegrableOn g I := by
    refine hi.mono' (hg.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    rw [Real.norm_eq_abs,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (hd.pos _ ht).le (abs_nonneg _))
  have h₁ : IntegrableOn (fun t => g t*t) I := by
    refine hi.mono' ((hg.mul (continuousOn_id' I)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd.pos _ ht),add_mul,one_mul,mul_comm]
    exact le_add_of_nonneg_left (abs_nonneg _)
  let f := fun t u => g t * min t (a u)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hx : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) :=
      h₀.aestronglyMeasurable.fst.mul
        (measurable_fst.min (ha.comp measurable_snd)).aestronglyMeasurable
    refine (integrable_prod_iff hx).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem hm] with t ht
      exact (he t ht).1.integrable.const_mul (g t)
    obtain ⟨C,hC,hb⟩ := hr.bound hd
    have hh : Integrable (fun t => |g t| * (R t - (α+β*t))) μ := by
      refine (hi.const_mul C).mono' ((hg.abs.mul ((hr.cont hd).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))).aestronglyMeasurable hm) ?_
      filter_upwards [ae_restrict_mem hm] with t ht
      have hp := hd.pos _ ht
      have hl : 0 ≤ R t - (α+β*t) := by
        rw [(he t ht).2,add_sub_cancel_left]
        exact integral_nonneg fun u => le_min hp.le (ha' u)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hl),← mul_assoc C, mul_comm (C * (1+t))]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (hb _ ht)) (abs_nonneg _)
    apply hh.congr
    filter_upwards [ae_restrict_mem hm] with t ht
    simp only [Function.uncurry,f,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (le_min (hd.pos _ ht).le (ha' _)),integral_const_mul]
    rw [(he t ht).2,add_sub_cancel_left]
  refine ⟨hf.integral_prod_right,?_⟩
  have h₂ : Integrable (fun t => α*g t + β*(g t*t)) μ :=
    (h₀.integrable.const_mul α).add (h₁.integrable.const_mul β)
  have hs : Integrable (fun t => ∫ u, f t u ∂ν) μ := hf.integral_prod_left
  have hswap := integral_integral_swap (f:=f) hf
  calc
    _ = ∫ t, (α*g t + β*(g t*t)) + (∫ u, f t u ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hm] with t ht
      rw [(he t ht).2]
      unfold f ν
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [integral_add h₂ hs,integral_add (h₀.integrable.const_mul α) (h₁.integrable.const_mul β),
        integral_const_mul,integral_const_mul,hswap]
      rfl

end Planar.MT
