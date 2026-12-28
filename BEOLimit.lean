import BEOBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

variable [Nontrivial (Space n)]

theorem angular (hk : PR.Solid K) (hi : 0∈interior K) (ha : ∀ j, PR.Solid (S j))
    (h₀ : ∀ j, 0∈interior (S j)) (hS : Near K S) :
    ∀ᵐ ω ∂σ n, Tendsto (fun j => power (S j) ω) atTop (𝓝 (power K ω)) := by
  filter_upwards [(hS.normals hk ha hi).1,sphere_touch hk hi,
    ae_all_iff.mpr (fun j => sphere_touch (ha j) (h₀ j))] with ω h₁ h₂ h₃
  have hg : Tendsto (fun j => gauge (S j) ω.1) atTop (𝓝 (gauge K ω.1)) := by
    rw [←h₂.eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ ω.1).continuous.tendsto _).comp h₁).congr'
      (Eventually.of_forall fun j => (h₃ j).eq)
  exact (hg.inv₀ (gauge_good hk hi (dir_nz ω)).ne').pow n

omit [Nontrivial (Space n)] in
theorem residual_bound (hk : PR.Solid K) (hi : 0∈interior K)
    {H : ℝ} (hL : 0<L) (hu : power K ω ≤ H) (hv : ‖nu K 0 ω‖≤L)
    (hf : |F ω|≤D ω) {z : ℝ × Space n} (hz : ‖z‖≤R) :
    |YJ.residual K F z.1 z.2 ω| ≤ H*(D ω+(R+L*R)) := by
  have hx := (norm_snd_le z).trans hz
  have hb : |z.1|≤R := (norm_fst_le z).trans hz
  have ha : |nu K 0 ω z.2|≤L*R :=
    ((nu K 0 ω).le_opNorm _).trans (mul_le_mul hv hx (norm_nonneg _) hL.le)
  rw [YJ.residual,abs_mul,abs_of_pos (ICX.radial_pos hk hi _)]
  exact mul_le_mul hu ((abs_sub _ _).trans
    (add_le_add hf ((abs_add_le ..).trans (add_le_add hb ha))))
    (abs_nonneg _) ((ICX.radial_pos hk hi _).le.trans hu)

omit [Nontrivial (Space n)] in
theorem residual_limit
    (hp : Tendsto (fun j => power (S j) ω) atTop (𝓝 (power K ω)))
    (hv : Tendsto (fun j => nu (S j) 0 ω) atTop (𝓝 (nu K 0 ω)))
    (hD : ∀ᶠ j in atTop, |V j ω| ≤ D ω) (hz : ∀ᶠ j in atTop, ‖Z j‖≤R) :
    Tendsto (fun j => YJ.residual (S j) (V j) (Z j).1 (Z j).2 ω-
      YJ.residual K (V j) (Z j).1 (Z j).2 ω) atTop (𝓝 0) := by
  have hq := ((hv.sub_const (nu K 0 ω)).norm.mul_const R)
  rw [sub_self,norm_zero,zero_mul] at hq
  have ht : Tendsto (fun j => nu K 0 ω (Z j).2-nu (S j) 0 ω (Z j).2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hq
    filter_upwards [hz] with j hj
    rw [Function.comp_apply,abs_sub_comm]
    exact ((nu (S j) 0 ω-nu K 0 ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hj) (norm_nonneg _))
  have hd := ((hp.sub_const (power K ω)).abs.mul_const (D ω+(R+‖nu K 0 ω‖*R)))
  rw [sub_self,abs_zero,zero_mul] at hd
  have h₁ : Tendsto (fun j => (power (S j) ω-power K ω)*
      (V j ω-((Z j).1+nu K 0 ω (Z j).2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hd
    filter_upwards [hz,hD] with j hj hj'
    rw [Function.comp_apply,abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hj'
      ((abs_add_le ..).trans (add_le_add ((norm_fst_le _).trans hj) ?_)))) (abs_nonneg _)
    exact ((nu K 0 ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hj) (norm_nonneg _))
  have h' := h₁.add (hp.mul ht)
  rw [mul_zero,zero_add] at h'
  refine h'.congr' (Eventually.of_forall fun j => ?_)
  unfold YJ.residual
  ring

end Planar.BEO
