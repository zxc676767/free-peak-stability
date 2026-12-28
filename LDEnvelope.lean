import LDNormal

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem profile_bound (K : Profile μ) :
    ∃ M > (0:ℝ), ∀ G : ℕ → Profile μ, closeTo K G →
      ∀ᶠ j in atTop, ∀ᵐ ω ∂μ.toSphere, (G j).r ω ≤ M ∧
        ∀ p, Contact (G j) ω p → ‖p‖ ≤ M := by
  obtain ⟨m,hm,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp K.hi)
  obtain ⟨B,hB⟩ := K.hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max (2/m) (B+1),lt_max_of_lt_left (by positivity),?_⟩
  intro G hG
  filter_upwards [close_near hG (half_pos hm),close_uniform hG 1 zero_lt_one] with j hj hu
  filter_upwards [K.ray,hu] with ω hω hw
  have h := hB _ hω.2.1
  simp only [id_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hω.1,norm_eq_of_mem_sphere,
    mul_one] at h
  exact ⟨(show (G j).r ω ≤ B+1 by linarith only [h,(abs_le.mp hw).2]).trans
    (le_max_right _ _),fun p hp => (hj.polar_norm hm (half_pos hm).le le_rfl hb hp.1).trans
      (le_max_left _ _)⟩

theorem scalar_two_sided {u v w : ℝ} (h : u≤v) (h' : v≤w) :
    |v| ≤ |u|+|w| := by
  rw [abs_le]
  exact ⟨by linarith only [h,neg_le_abs u,abs_nonneg w],
    by linarith only [h',le_abs_self w,abs_nonneg u]⟩

variable {K : Profile μ} {G H : ℕ → Profile μ}
    {δ a : ℕ → ℝ} {b : ℕ → E} {A : ℝ}
def trialError (K G H : Profile μ) (δ a : ℝ) (b : E) (ω : S) :=
  (H.r ω - G.r ω)/δ - K.r ω*(normal K ω b+a)

theorem trial_envelope (hG : closeTo K G) (hH : closeTo K H)
    (hδ : ∀ j, 0<δ j)
    (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hh : ∀ᶠ j in atTop, 0 ≤ 1+δ j*a j ∧ Trial (G j) (H j) (δ j) (a j) (b j)) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ᵐ ω ∂μ.toSphere,
      |trialError K (G j) (H j) (δ j) (a j) (b j) ω| ≤ C := by
  obtain ⟨M,hM,h⟩ := profile_bound K
  have hk : closeTo K (fun _ => K) := by simp [closeTo]
  refine ⟨3*(M*(M*A)+M*A),?_⟩
  filter_upwards [h G hG,h H hH,h _ hk,hB,hh] with j hg hh' hk' hb ht
  filter_upwards [hg,hh',hk',(G j).ray,(H j).ray,K.ray,normal_ae K]
    with ω hg' hu hv hr hs hr' hn
  obtain ⟨p,hp⟩ := contact_exists (G j) hr
  obtain ⟨q,hq⟩ := contact_exists (H j) hs
  have hd := trial_squeeze ht.2 (hδ j) ht.1 ⟨hr.1,hr.2.1⟩ ⟨hs.1,hs.2.1⟩ hp hq
  have aux (x r : ℝ) (hx : 0<x) (hx' : x≤M) (hr : 0<r) (hr' : r≤M)
      (z : E →L[ℝ] ℝ) (hz : ‖z‖ ≤ M) :
      |x*z (b j)+r*a j| ≤ M*(M*A)+M*A := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos hx]
      exact mul_le_mul hx' ((z.le_opNorm _).trans (mul_le_mul hz hb.1
        (norm_nonneg _) hM.le)) (abs_nonneg _) hM.le
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul hr' hb.2 (abs_nonneg _) hM.le
  have h₁ := aux _ _ hs.1 hu.1 hr.1 hg'.1 q (hu.2 _ hq)
  have h₂ := aux _ _ hr.1 hg'.1 hr.1 hg'.1 p (hg'.2 _ hp)
  have h₃ := aux _ _ hr'.1 hv.1 hr'.1 hv.1 (normal K ω) (hv.2 _ hn.1)
  unfold trialError
  rw [mul_add]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,h₂,h₃,scalar_two_sided hd.1 hd.2]

end Planar.LD

