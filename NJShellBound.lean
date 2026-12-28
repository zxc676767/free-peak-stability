import NJShell
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable [Nontrivial (Space n)] {L' : ℝ≥0}

def onRay (F : Space n → Space n) (z : Space n) (f : Dir n → ℝ) (ω : Dir n) :=
  F (z+f ω • ω.1)

theorem shell_estimate {f g p : Dir n → ℝ}
    (hA : IsCompact A) (hB : IsCompact B) (hs : IsCompact S)
    (hF : LipschitzWith L F) (hG : LipschitzWith L' G)
    (hm : 0 < m) (ht : 0<τ) (hp : ∀ ω, m ≤ p ω - 2*τ)
    (hf : ∀ᵐ ω ∂σ n, |f ω-p ω|≤τ) (hg : ∀ᵐ ω ∂σ n, |g ω-p ω|≤τ)
    (hA' : ∀ ω, ∀ t∈Ioc 0 (f ω), z+t • ω.1 ∈ A)
    (hB' : ∀ ω, ∀ t∈Ioc 0 (g ω), z+t • ω.1 ∈ B)
    (hs' : ∀ ω, ∀ t∈Ioc (p ω-2*τ) (p ω-τ), z+t • ω.1 ∈ S)
    (he : (∫ x in A, energy F x) ≤ D)
    (he' : (∫ x in B, energy G x) ≤ D) :
    (∫ ω, ‖onRay F z f ω - onRay G z g ω‖^2 ∂σ n) ≤
      18 * coeff n m * D * τ + 3 * coeff n m / τ * (∫ x in S, diff F G x) := by
  have hj : IntegrableOn (diff F G) S :=
    ((hF.continuous.sub hG.continuous).norm.pow 2).continuousOn.integrableOn_compact hs
  obtain ⟨hi₁,hu₁,ha₁⟩ := polar z (cost_int hA hF)
  obtain ⟨hi₂,hu₂,ha₂⟩ := polar z (cost_int hB hG)
  obtain ⟨hi₃,hu₃,ha₃⟩ := polar z (hj.integrable_indicator hs.measurableSet)
  let e := coeff n m
  let b := τ*(3*τ*e)
  let d := fun ω => ‖onRay F z f ω - onRay G z g ω‖^2
  have hv : (∫ ω, τ*d ω ∂σ n) ≤
      ∫ ω, 3*(b * rad z (cost A F) ω + e * rad z (S.indicator (diff F G)) ω
        + b * rad z (cost B G) ω) ∂σ n := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg ht.le (sq_nonneg _))
      ((((hi₁.const_mul b).add (hi₃.const_mul e)).add (hi₂.const_mul b)).const_mul 3) ?_
    filter_upwards [hf,hg,ha₁,ha₂,ha₃,ray_diff z hF,ray_diff z hG]
      with ω hf' hg' h₁ h₂ h₃ h₄ h₅
    unfold b e
    simpa only [mul_assoc,d,onRay] using shell_ray hF hG h₄ h₅ h₁ h₂ h₃ hm ht
      (hp ω) hf' hg' (hA' ω) (hB' ω) (hs' ω)
  rw [integral_const_mul,integral_const_mul,
    integral_add (f:=fun ω => b * rad z (cost A F) ω + e * rad z (S.indicator (diff F G)) ω)
      ((hi₁.const_mul b).add (hi₃.const_mul e)) (hi₂.const_mul b),
    integral_add (hi₁.const_mul b) (hi₃.const_mul e),integral_const_mul,
    integral_const_mul,integral_const_mul,hu₁,hu₂,hu₃] at hv
  unfold cost at hv
  rw [integral_indicator hA.measurableSet, integral_indicator hB.measurableSet,
    integral_indicator hs.measurableSet] at hv
  have hb : 0≤b := by unfold b e; have := coeff_pos n hm;positivity
  apply le_of_mul_le_mul_left _ ht
  refine hv.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hb) le_rfl)
      (mul_le_mul_of_nonneg_left he' hb)) (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
  unfold b e
  field_simp
  ring

end Planar.NJ

