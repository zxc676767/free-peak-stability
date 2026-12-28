import BBZShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

variable {k b : ℕ → ℝ} {z : ℕ → Space n} {β : ℝ}

/-- Recover both parameters by dividing by the same nonvanishing difference
of inverse radii. No interior condition on the apex is required. -/
theorem solve (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hy : 0<y) (ht : y<t)
    (he : ∀ᶠ j in atTop, k j-1=b j*factor s y t (k j))
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hx : Tendsto (fun j => (d j)⁻¹ • (factor s y t (k j) • z j)) atTop (𝓝 x)) :
    Tendsto (fun j => b j/d j) atTop (𝓝 (β/((T s y)⁻¹-(T s t)⁻¹))) ∧
    Tendsto (fun j => (d j)⁻¹ • z j) atTop (𝓝 (((T s y)⁻¹-(T s t)⁻¹)⁻¹ • x)) := by
  have hp := YL.shift_pos s hy ht
  have hk : Tendsto k atTop (𝓝 1) := by
    have h := (hd'.mul ha).const_add 1
    rw [zero_mul,add_zero] at h
    exact h.congr' (Eventually.of_forall fun j => QB.scale_identity (hd j) _)
  have hf : Tendsto (fun j => factor s y t (k j)) atTop
      (𝓝 ((T s y)⁻¹-(T s t)⁻¹)) := by
    simpa only [one_mul] using (hk.mul_const (T s t)⁻¹).const_sub (T s y)⁻¹
  constructor
  · refine (ha.div hf hp.ne').congr' ?_
    filter_upwards [he,hf.eventually_const_lt hp] with j hj hj'
    rw [Pi.div_apply,hj,div_right_comm,mul_div_cancel_right₀ _ hj'.ne']
  refine ((hf.inv₀ hp.ne').smul hx).congr' ?_
  filter_upwards [hf.eventually_const_lt hp] with j hj
  rw [smul_comm,inv_smul_smul₀ hj.ne']

end Planar.BBZ

