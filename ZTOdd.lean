import ZTAntipodal
import QCResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension NP NJ OP
variable {n : ℕ} {K : Set (Space n)} {F : Dir n → ℝ}

private theorem cost_even (hk : PR.Solid K) (hz : 0∈interior K)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω) = -F ω)
    (b : ℝ) (x : Space n) : QC.cost K F b x = QC.cost K F (-b) x := by
  refine ((antipodal n).integral_comp measurableEmbedding_neg
    (fun ω => power K ω * |F ω-(b+nu K 0 ω x)|)).symm.trans ?_
  unfold QC.cost
  apply integral_congr_ae
  filter_upwards [hF,nu_odd hk hz hK] with ω hω hν
  simp only [power_even hK,hω,hν,ContinuousLinearMap.neg_apply]
  rw [show -F ω-(b+ -nu K 0 ω x)= -(F ω-(-b+nu K 0 ω x)) by ring,abs_neg]

private theorem cost_int (hk : PR.Solid K) (hz : 0∈interior K) (hf : MemLp F 2 (σ n))
    (b : ℝ) (x : Space n) :
    Integrable (fun ω => power K ω * |F ω-(b+nu K 0 ω x)|) (σ n) := by
  have hn : ∀ ω, 0<power K ω := fun ω => pow_pos (ray hk hz (dir_nz ω)).1 _
  refine ((QC.rate_int hk hz hf).sub (QC.move_int hk hz b x)).abs.congr ?_
  filter_upwards with ω
  simp only [Pi.sub_apply,←mul_sub,abs_mul,abs_of_pos (hn ω)]

/-- Symmetrization in the intercept does not increase the cost. -/
theorem odd_cost (hk : PR.Solid K) (hz : 0∈interior K) (hf : MemLp F 2 (σ n))
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω) = -F ω)
    (b : ℝ) (x : Space n) : QC.cost K F 0 x ≤ QC.cost K F b x := by
  suffices 2*QC.cost K F 0 x ≤ QC.cost K F b x + QC.cost K F (-b) x by
    rw [←cost_even hk hz hK hF] at this
    linarith only [this]
  unfold QC.cost
  rw [←integral_const_mul,←integral_add (cost_int hk hz hf b x) (cost_int hk hz hf (-b) x)]
  refine integral_mono ((cost_int hk hz hf 0 x).const_mul 2)
    ((cost_int hk hz hf b x).add (cost_int hk hz hf (-b) x)) ?_
  intro ω
  simp only [Pi.add_apply,zero_add,←mul_add]
  rw [mul_left_comm 2 (power K ω)]
  apply mul_le_mul_of_nonneg_left _ (show 0≤power K ω from pow_nonneg (ray hk hz (dir_nz ω)).1.le n)
  have h := abs_add_le (F ω-(b+nu K 0 ω x)) (F ω-(-b+nu K 0 ω x))
  rw [show F ω-(b+nu K 0 ω x)+(F ω-(-b+nu K 0 ω x)) =
      2*(F ω-nu K 0 ω x) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h

theorem odd_best [Nontrivial (Space n)] {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
    (h : QC.Motion K S H d F) (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω) = -F ω) :
    ∃ x, QC.best K F=QC.cost K F 0 x := by
  obtain ⟨b,x,hx⟩ := h.minimizer
  exact ⟨x,le_antisymm (h.best_le 0 x)
    ((odd_cost h.body h.interior h.square hK hF b x).trans_eq hx.symm)⟩

end Planar.ZT
