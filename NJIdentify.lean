import NJMark
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable [Nontrivial (Space n)] {W : Edge n}

/-- A trace of the interior L² field, characterized by radial shell
averages. Band width tends to zero while the shell stays inside K. -/
def IsTrace (K : Set (Space n)) (z : Space n) (V : Velocity n) (W : Edge n) :=
  ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∀ τ, 0 < τ → τ ≤ m/2 →
    (∀ᵐ ω ∂σ n, IntegrableOn (discrepancy z V W ω) (band (radius K z ω) τ)) ∧
    Integrable (mark K z V W τ) (σ n) ∧
    (∫ ω, mark K z V W τ ω ∂σ n) ≤ B*τ^2

theorem mark_estimate (hK : PR.Solid K) (hz : z∈interior K) (hA : PR.Solid A)
    (hz' : z∈interior A) (hs : IsCompact S) (hF : LipschitzWith L F)
    (hm : 0<m) (ht : 0<τ) (ha : ∀ ω, m≤radius K z ω-2*τ)
    (h₁ : ∀ᵐ ω ∂σ n, |radius A z ω - radius K z ω|≤τ)
    (hs' : ∀ ω, ∀ t∈band (radius K z ω) τ, z+t • ω.1 ∈ S)
    (hb : (∫ x in A, energy F x) ≤ D) (V : Velocity n) (W : Edge n) :
    (∀ᵐ ω ∂σ n, IntegrableOn (discrepancy z V W ω) (band (radius K z ω) τ)) ∧
    Integrable (mark K z V W τ) (σ n) ∧
    (∫ ω, mark K z V W τ ω ∂σ n) ≤
      3 * (τ * (∫ ω, ‖trace F A z ω-W ω‖^2 ∂σ n) +
        (τ*(3*τ*coeff n m))*D + coeff n m * ∫ x in S, diff F V x) := by
  have hp : MemLp F 2 (volume.restrict S) := by
    rw [memLp_two_iff_integrable_sq_norm hF.continuous.aestronglyMeasurable]
    exact (hF.continuous.norm.pow 2).continuousOn.integrableOn_compact hs
  have hj : IntegrableOn (diff F V) S :=
    (memLp_two_iff_integrable_sq_norm (hp.sub ((Lp.memLp V).restrict S)).1).mp
      (hp.sub ((Lp.memLp V).restrict S))
  obtain ⟨hi₁,hu₁,ha₁⟩ := polar z (cost_int hA.compact hF)
  obtain ⟨hi₂,hu₂,ha₂⟩ := polar z (hj.integrable_indicator hs.measurableSet)
  have htr : MemLp (trace F A z) 2 (σ n) :=
    (trace_c hF.continuous hA hz').memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p := fun ω => ‖trace F A z ω-W ω‖^2
  have hi₃ : Integrable p (σ n) :=
    (memLp_two_iff_integrable_sq_norm (htr.sub (Lp.memLp W)).1).mp (htr.sub (Lp.memLp W))
  let e := coeff n m
  let b := τ*(3*τ*e)
  let g := fun ω => 3*(τ * p ω + b * rad z (cost A F) ω + e * rad z (S.indicator (diff F V)) ω)
  have hg : Integrable g (σ n) :=
    (((hi₃.const_mul τ).add (hi₁.const_mul b)).add (hi₂.const_mul e)).const_mul _
  have hw : ∀ᵐ ω ∂σ n, IntegrableOn (discrepancy z V W ω) (band (radius K z ω) τ) ∧
      mark K z V W τ ω ≤ g ω := by
    filter_upwards [h₁,ha₁,ha₂,ray_diff z hF] with ω h₁' h₂ h₃ h₄
    exact mark_bound (W:=W) hF h₄ h₂ h₃ hm ht (ha ω) h₁' (ray_mem hA hz' ω) (hs' ω)
  have hi : Integrable (mark K z V W τ) (σ n) := by
    refine hg.mono' (mark_meas hK hz V W τ).aestronglyMeasurable ?_
    filter_upwards [hw] with ω hω
    have hm' : 0 ≤ mark K z V W τ ω := integral_nonneg (fun _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hm']
    exact hω.2
  refine ⟨hw.mono (fun _ ha => ha.1),hi,
    (integral_mono_ae hi hg (hw.mono fun _ ha => ha.2)).trans ?_⟩
  unfold g
  rw [integral_const_mul,
    integral_add (f:=fun ω => τ * p ω + b * rad z (cost A F) ω)
      ((hi₃.const_mul τ).add (hi₁.const_mul b)) (hi₂.const_mul e),
    integral_add (hi₃.const_mul τ) (hi₁.const_mul b),integral_const_mul,
    integral_const_mul,integral_const_mul,hu₁,hu₂,cost,integral_indicator hA.compact.measurableSet,
    integral_indicator hs.measurableSet]
  have he := coeff_pos n hm
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
      (by unfold b e;positivity))) le_rfl) (by norm_num)

end Planar.NJ

