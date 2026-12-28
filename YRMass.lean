import YRSigned

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)}
  {F : Dir n → ℝ} {d k : ℕ → ℝ} {Z : ℕ → Space n} {β : ℝ} {x : Space n}

theorem Strong.integral {U : ℕ → Dir n → ℝ} (h : Strong U F) :
    Tendsto (fun j => ∫ ω, U j ω ∂σ n) atTop (𝓝 (∫ ω, F ω ∂σ n)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h.error
  filter_upwards [h.seq] with j hj
  rw [Real.dist_eq,←integral_sub hj h.lim]
  exact abs_integral_le_integral_abs

/-- Translation leaves the total radial mass unchanged. -/
theorem translation_mass (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K) (x : Space n) :
    (∫ ω, power K ω*(0+nu K 0 ω x) ∂σ n)=0 := by
  let a := fun j : ℕ => 1/((j:ℝ)+1)
  have ha (j) : 0<a j := by unfold a; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Near K (fun _ => K) := by simp [Near]
  have hb : Tendsto (fun j => (1-1)/a j) atTop (𝓝 0) := by simp
  have hc : Tendsto (fun j => (a j)⁻¹ • a j • x) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun j => (inv_smul_smul₀ (ha j).ne' x).symm)
  have h := affine hn hk hz hh (fun _ => hk) (k:=fun _ => 1) (Z:=fun j => a j • x)
    ha ht (fun _ => one_pos) hb hc
  obtain ⟨_,hs,hi⟩ := QB.shell_geometry hk hz hh (fun _ => hk) (k:=fun _ => 1)
    (Z:=fun j => a j • x) ha ht (fun _ => one_pos) hb hc
  refine tendsto_nhds_unique h.integral (tendsto_const_nhds.congr' ?_)
  filter_upwards [hi] with j hj
  obtain ⟨h₁,h₂⟩ := power_mass hn hk hz
  obtain ⟨h₃,h₄⟩ := power_mass hn (hs j) hj.2
  rw [integral_div,integral_sub h₃ h₁,h₂,h₄,shell_vol _ _ zero_le_one,
    one_pow,one_mul,sub_self,zero_div]

theorem affine_mass (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K) (β : ℝ) (x : Space n) :
    (∫ ω, power K ω*(β+nu K 0 ω x) ∂σ n) = volume.real K*n*β := by
  have hm := QC.move_int hk hz 0 x
  have hv := translation_mass hn hk hz x
  simp only [zero_add] at hm hv
  obtain ⟨hi,he⟩ := power_mass hn hk hz
  simp only [mul_add]
  rw [integral_add (hi.mul_const _) hm,integral_mul_const,he,hv,add_zero]

end Planar.YR
