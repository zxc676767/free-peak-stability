import NQTransfer

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

theorem gap_zero (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (h₀ : slack s u v f = 0) :
    (∫ y in Ioi (0:ℝ), gap s u v f y) = 0 := by
  have hi := delta_int hs (profile_arc hf hn) (lifted_arc hn hs h hf) u v
  have he : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), gap s u v f y * |JS.q u v y| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      hi).mp h₀
  apply integral_eq_zero_of_ae
  filter_upwards [he,ae_restrict_of_ae (show ∀ᵐ y : ℝ, y ≠ u from by rw [ae_iff];simp),
    ae_restrict_of_ae (show ∀ᵐ y : ℝ, y ≠ v from by rw [ae_iff];simp)] with y he hu hv
  have hq : JS.q u v y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
  exact (mul_eq_zero.mp he).resolve_right (abs_ne_zero.mpr hq)

theorem fixed_slack (hf : Law s f) (he : f = recon s u v f) :
    slack s u v f = 0 := by
  have eq : lifted s u v f = profile s f := by
    unfold lifted ratioM
    simp only [←he,div_self hf.M_eq.1.ne',Real.one_rpow,one_mul]
  rw [slack,eq]
  simp [JS.delta,JS.diff]

theorem slack_iff_ae (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    slack s u v f = 0 ↔ f =ᵐ[volume] recon s u v f := by
  have hg := (reconstruct hn hs hf h.lo h.hi).1
  refine ⟨fun h₀ => ?_,fun he => fixed_slack hf ((JI.identify_ae hf hg).mp he)⟩
  have ht := (tv_gap hn hs h hf hc).trans_eq (gap_zero hn hs h hf h₀)
  have hi : Integrable (fun x => |f x-recon s u v f x|) := (hf.integrable.sub hg.integrable).abs
  have hz : (∫ x, |f x-recon s u v f x|) = 0 := by
    have he := le_antisymm ht (FP.tv_nonneg f (recon s u v f))
    rw [BL.tv] at he
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem slack_iff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    slack s u v f = 0 ↔ f = recon s u v f :=
  (slack_iff_ae hn hs h hf hc).trans (JI.identify_ae hf (reconstruct hn hs hf h.lo h.hi).1)

end Planar.NQ
