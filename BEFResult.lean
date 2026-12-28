import BEFBound
import BEFPoly
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

/-- Right derivative at each normal, allowing lower-dimensional faces in
either summand. New normals are covered by the unconditional sign bound. -/
theorem atom (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B) (F : NN.Frame l) :
    ∃ d : ℝ, 0≤d ∧
      Tendsto (fun t : ℝ => (mass (A+t • B) F-mass A F)/t) (𝓝[>] 0) (𝓝 d) ∧
      (0<mass A F → (n:ℝ)*(mass B F/mass A F)^(1/(n:ℝ))*mass A F≤d) := by
  obtain ⟨P,_,he⟩ := polynomial ha hb F
  have h₀ : P.eval 0=mass A F := by
    simpa only [Set.zero_smul_set hb.nonempty,add_zero] using he 0 le_rfl
  have hlim : Tendsto (fun t : ℝ => (mass (A+t • B) F-mass A F)/t)
      (𝓝[>] 0) (𝓝 (P.derivative.eval 0)) := by
    apply (P.hasDerivAt 0).tendsto_slope_zero_right.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add,he _ (show 0<t from ht).le,h₀,smul_eq_mul,inv_mul_eq_div]
  refine ⟨_,ge_of_tendsto hlim ?_,hlim,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    exact div_nonneg (sub_nonneg.mpr (mono ha hb ht'.le F)) ht'.le
  intro hx
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  have hw := Real.rpow_nonneg (div_nonneg (mass_nn B F) hx.le) (1/(n:ℝ))
  have h := (mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow ((show (-2:ℝ)≤0 by norm_num).trans (mul_nonneg ht'.le hw)) n)
    hx.le).trans (lower hn ha hb ht'.le F hx)
  rw [le_div_iff₀ ht']
  linarith only [h]

end Planar.BEF
