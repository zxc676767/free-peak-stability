import OCShift
import OCEnvelope
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}
open LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {b : Ω → ℝ}

theorem majorant {F : Dual 2 → ℝ} {D : ℝ}
    (hw : Weight μ b R) (hf : ∀ x, |F x| ≤ D*supVal LH.disk x) :
    ∀ᵐ ω ∂μ, ‖act M e b F ω‖ ≤ D*(b ω*M.obs (e ⁻¹' LH.disk) ω) := by
  rw [← angular_support M e LH.disk_body]
  filter_upwards [hw.bounds,M.nl,M.nr,M.U.nn,M.D.nn] with ω hb hl hr hu hd
  have h (x : Dual 2) (t : ℝ) (ht : 0≤t) :
      |t*F x| ≤ D*(t*supVal LH.disk x) := by
    rw [abs_mul,abs_of_nonneg ht,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hf x) ht
  rw [Real.norm_eq_abs,act,abs_mul,abs_of_nonneg hb.1,mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _ hb.1
  simp only [angular,mul_comm (F _) (M.U.m _),mul_comm (F _) (M.D.m _),
    mul_comm (supVal _ _) (M.U.m _),mul_comm (supVal _ _) (M.D.m _),mul_add D]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h _ _ hr) (h _ _ hl)))
      (h _ _ hu))) (h _ _ hd))

variable {A B C : ℕ → Set (Space 2)} {w : ℕ → Space 2} {δ : ℕ → ℝ}
  {q : ℕ → ℕ} {U : Dual 2 → ℝ}

theorem pass (hA : ∀ j, PR.Solid (A j)) (hB : ∀ j, PR.Solid (B j))
    (hu : Continuous U) (ht : Tracks A B w δ q U) (hw : Weight μ b R) (hp : M.test e b P) :
    Tendsto (fun j => (mixed (A (q j)) P-mixed (B (q j)) P)/δ (q j))
      atTop (𝓝 (∫ ω, act M e b U ω ∂μ)) := by
  let F (j) := pairChange (A (q j)) (B (q j)) (w (q j)) (δ (q j))
  have hc := isCompact_closedBall (0:Dual 2) 1
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  let G (ω) := (|D|+1)*(b ω*M.obs (e ⁻¹' LH.disk) ω)
  have hg : Integrable G μ :=
    (hw.int (M.int (LH.disk_body.pre e))).const_mul _
  have hi (j) : Integrable (act M e b (F j)) μ :=
    formula_int (hA _) (hB _) _ _ hw
  have hb : ∀ᶠ j in atTop, ∀ᵐ ω ∂μ, ‖act M e b (F j) ω‖ ≤ G ω := by
    filter_upwards [ht.uniform hu _ hc 1 zero_lt_one] with j hj
    apply majorant hw
    apply global_bound (hA _) (hB _) (by positivity)
    intro x hx
    have hl := hD x hx
    rw [Real.norm_eq_abs] at hl
    linarith only [hl,hj x hx,le_abs_self D,abs_sub_abs_le_abs_sub (F j x) (U x)]
  have hx (x : Dual 2) : Tendsto (fun j => F j x) atTop (𝓝 (U x)) :=
    ht id strictMono_id _ x tendsto_const_nhds
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun j => act M e b (F j) ω) atTop (𝓝 (act M e b U ω)) := by
    apply Eventually.of_forall
    intro ω
    exact ((((hx _).const_mul _).add ((hx _).const_mul _)).add
      ((hx _).mul_const _) |>.add ((hx _).mul_const _)).const_mul _
  refine (tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun j => (hi j).aestronglyMeasurable) hb hg hl).congr' ?_
  exact Eventually.of_forall fun j => paired (hA _) (hB _) _ _ hw hp

end Planar.OC
