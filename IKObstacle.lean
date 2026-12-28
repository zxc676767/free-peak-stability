import IKNest
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IK
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable {J : ℕ → Set (Space n)} {r s c k : ℝ} {a : ℕ → ℝ}

theorem obstacle [Nontrivial (Space n)] (h : OP.Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 r)) (hr : r∈Ioo (0:ℝ) 1)
    (hm : ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧
      ∀ x∈H j, a j • x + (1-a j) • Z j ∈ S j) :
    Tendsto (fun j => ∫ ω, violation (J j) (Z j) (d j) (fun w => offset r*F w) ω ∂σ n)
      atTop (𝓝 0) := by
  have hs := aligned_bodies h
  obtain ⟨_,_,hss⟩ := PC.inner h.body h.center hs h.nearC
  have hu : Tendsto (fun i => offset (a i)) atTop (𝓝 (offset r)) :=
    (ha.const_add 1).neg.div (ha.const_sub 1) (sub_pos.mpr hr.2).ne'
  have hf := h.square.integrable (by norm_num)
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let L := ∫ _ : Dir n, (1:ℝ) ∂σ n
  have hc : Continuous (fun ε : ℝ => |offset r| *(ε*L)) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), |offset r| *(ε*L)<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := (hu.abs.mul ((h.trace.const_mul (1/ε)).const_add (ε*L))).add
    ((hu.sub_const (offset r)).abs.mul_const (∫ ω, |F ω| ∂σ n))
  rw [mul_zero,add_zero,sub_self,abs_zero,zero_mul,add_zero] at h₂
  filter_upwards [hm,hss,h₂.eventually_lt_const hε'] with j hj hj' h₂'
  have hi := OR.integrable_loss (h.left j) (h.right j) (hs j) hj'.1 (good_two h.square) (2*d j)
  have hv := obstacle_integrable (hs j) hj'.1 (hf.const_mul (offset r)) (Z j) (d j)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => le_max_right _ _))]
  refine lt_of_le_of_lt ?_ h₂'
  have hi' := ((integrable_const (μ:=σ n) (1:ℝ)).const_mul ε).add (hi.const_mul (1/ε))
  unfold L error
  erw [←integral_const_mul ε,←integral_const_mul (1/ε),←integral_add
    ((integrable_const 1).const_mul ε) (hi.const_mul (1/ε)),←integral_const_mul,←integral_const_mul,
    ←integral_add (hi'.const_mul _) (hf.abs.const_mul _)]
  refine integral_mono_ae hv ((hi'.const_mul _).add (hf.abs.const_mul _)) ?_
  filter_upwards [sphere_touch (hs j) hj'.1] with ω hω
  have hg := point (h.left j) (h.right j) (h.midpoint j) hω (h.pos j) hj.1 hj.2
  simp only [violation,Pi.add_apply,OQ.loss,mul_one]
  let y := (supVal (H j) (nu (J j) 0 ω)-supVal (S j) (nu (J j) 0 ω))/(2*d j)
  have ht : |y-F ω| ≤ ε+1/ε*|y-F ω|^2 := by
    rw [div_mul_eq_mul_div,add_div' _ _ _ hε.ne',le_div_iff₀ hε]
    nlinarith only [sq_nonneg (|y-F ω|-ε),sq_nonneg |y-F ω|,sq_nonneg ε]
  apply max_le
  · calc
      _ ≤ offset (a j)*y-offset r*F ω := sub_le_sub_right hg _
      _ = offset (a j)*(y-F ω)+(offset (a j)-offset r)*F ω := by ring
      _ ≤ _ := by
        apply add_le_add
        · refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        · rw [←abs_mul]
          exact le_abs_self _
  · exact add_nonneg (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans ht))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end Planar.IK