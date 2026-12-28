import XUTransfer

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension NP NJ OP OQ HG BL
variable {n : ℕ} [Nontrivial (Space n)] {K : Set (Space n)}
  {S H : ℕ → Set (Space n)} {F : Dir n → ℝ} {d : ℕ → ℝ}

theorem signed_motion (h : QC.Motion K S H d F)
    (h₀ : (∫ ω, power K ω * F ω ∂σ n)=0) :
    Tendsto (fun j => (volume.real (S j)-volume.real (H j))/d j) atTop (𝓝 0) := by
  obtain ⟨_,_,hi⟩ := PC.inner h.body h.interior h.left h.first
  obtain ⟨_,_,hj⟩ := PC.inner h.body h.interior h.right h.last
  have h₁ := QA.radial_limit h.pos h.body h.interior h.left h.right h.first h.last h.scale
    (good_two h.square) h.trace₁ h.trace₂
  have h₂ := (QC.rate_int h.body h.interior h.square).const_mul (n:ℝ)
  have hh : Tendsto (fun j => (n:ℝ)*((volume.real (S j)-volume.real (H j))/d j)) atTop
      (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₁
    filter_upwards [hi,hj] with j hs hh
    obtain ⟨hs',es⟩ := power_mass h.pos (h.left j) hs.1
    obtain ⟨hh',eh⟩ := power_mass h.pos (h.right j) hh.1
    have hl := abs_integral_le_integral_abs (μ:=σ n)
      (f:=fun ω => (power (S j) ω-power (H j) ω)/d j-(n:ℝ)*(power K ω*F ω))
    rw [integral_sub (f:=fun ω => (power (S j) ω-power (H j) ω)/d j)
      ((hs'.sub hh').div_const _) h₂,integral_div,integral_sub hs' hh',
      integral_const_mul,h₀,mul_zero,sub_zero,es,eh,←sub_mul,mul_comm _ (n:ℝ),mul_div_assoc] at hl
    simpa only [mul_assoc (n:ℝ)] using hl
  have hn : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr h.pos.ne'
  simpa only [mul_div_cancel_left₀ _ hn,zero_div] using hh.div_const (n:ℝ)

theorem moved_motion (h : QC.Motion K S H d F) (x : Space n) :
    Tendsto (fun j => delta (S j) (shell (H j) (d j • x) 1)/d j)
      atTop (𝓝 (QC.cost K F 0 x)) := by
  refine h.limit (Z:=fun j => d j • x) (k:=fun _ => 1) (fun _ => one_pos) (by simp) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
    (inv_smul_smul₀ (h.scale j).ne' x).symm)

end Planar.ZU
