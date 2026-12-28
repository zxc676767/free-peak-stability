import OPAligned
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

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
  {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n} {W : Edge n}
  {P : ℕ → ℝ≥0} {D' : ℝ}
variable {G : ℕ → Set (Space n)}



def component (K : Set (Space n)) (z : Space n) (W : Edge n) (ω : Dir n) :=
  nu K z ω (W ω)

theorem component_mem (W : Edge n) (_hM : 0<M)
    (hk : ∀ᵐ ω ∂σ n, ‖nu K z ω‖ ≤ M) :
    MemLp (component K z W) 2 (σ n) := by
  have hm := (Lp.stronglyMeasurable W).measurable.aemeasurable (μ:=σ n)
  refine ((Lp.memLp W).norm.const_mul M).mono'
    (eval_meas (OQ.nu_meas K z) hm).aestronglyMeasurable ?_
  filter_upwards [hk] with ω hω
  exact ((nu K z ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

theorem component_L2 [Nontrivial (Space n)] (hk : PR.Solid K)
    (hc : ∀ j, PR.Solid (C j)) (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hz : z∈interior K) (W : Edge n) :
    MemLp (component K z W) 2 (σ n) ∧ ∃ M>0,
    (∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, ‖nu (C j) z ω‖ ≤ M) ∧
    (∀ᶠ j in atTop, MemLp (component (C j) z W) 2 (σ n)) ∧
    Tendsto (fun j => ∫ ω, (component (C j) z W ω-component K z W ω)^2 ∂σ n)
      atTop (𝓝 0) := by
  obtain ⟨ht,M,hM,hK,hC⟩ := OQ.Near.normals hd hk hc hz
  have h₀ := component_mem W hM hK
  have h₁ := hC.mono fun _ hj => component_mem W hM hj
  refine ⟨h₀,M,hM,hC,h₁,?_⟩
  let f := fun ω => (2*M)^2*‖W ω‖^2
  have hf : Integrable f (σ n) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp W).1).mp (Lp.memLp W)).const_mul _
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf ?_
  · filter_upwards [h₁] with j hj
    exact (hj.1.sub h₀.1).pow 2
  · filter_upwards [hC] with j hj
    filter_upwards [hK,hj] with ω hk' hj'
    have h (p : Dual n) (hp : ‖p‖ ≤ M) : |p (W ω)| ≤ M * ‖W ω‖ :=
      (p.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    unfold f component
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs,←mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans ((add_le_add (h _ hj') (h _ hk')).trans_eq (by ring))) 2
  filter_upwards [ht] with ω hω
  have hu := ((ContinuousLinearMap.apply ℝ ℝ (W ω)).continuous.tendsto _).comp hω
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,sub_self,
    zero_pow (by norm_num : (2:ℕ)≠0),component] using
    (hu.sub_const (nu K z ω (W ω))).pow 2

end Planar.OP
