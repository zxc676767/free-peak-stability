import XRMeas

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem area_model (h : Anchored S) (hg : 0≤γ) (η t : ℝ) :
    volume.real (model A γ η t) =
      (max (t-γ*η) 0)^2 + S.width*γ*max (t-γ*η) 0 := by
  rcases le_or_gt 0 (t-γ*η) with ht|ht
  · have he : model A γ η t = LB.Patch.splitE ⁻¹' ((t-γ*η) • A + PX.vertical γ) := by
      ext q
      exact ⟨And.right,fun h => ⟨ht,h⟩⟩
    have ha : KL.Body A := ⟨S.compact,S.convex,⟨_,S.first⟩⟩
    have hv := PX.vertical_body hg
    have hk := ((ha.smul (t-γ*η)).add hv).compact
    have hm := PX.vertical_mixed S hg
    rw [KL.mixed,PX.vertical_vol,h.vol] at hm
    have hp := KL.polynomial ha hv ht zero_le_one
    rw [one_smul,one_pow,PX.vertical_vol,h.vol] at hp
    rw [he,max_eq_left ht]
    refine (congrArg ENNReal.toReal
      (LB.Patch.split_mp.measure_preimage hk.measurableSet.nullMeasurableSet)).trans ?_
    change volume.real ((t-γ*η) • A + PX.vertical γ) = _
    rw [hp]
    linear_combination (t-γ*η)*hm
  have he : model A γ η t = ∅ := Set.eq_empty_of_forall_not_mem fun _ h => (not_le.mpr ht) h.1
  rw [he,measureReal_empty,max_eq_right ht.le]
  ring

theorem area_error (h : Anchored S) (hg : 0<γ) (hη : |η|≤B) (ht : 0<t) :
    |volume.real (model A γ η t)-t^2-γ*t*(S.width-2*η)| ≤
      γ^2*(B^2+S.width*B) := by
  have hW := S.pos
  have hB := (abs_nonneg _).trans hη
  rw [area_model h hg.le]
  rcases le_total 0 (t-γ*η) with h₀|h₀
  · rw [max_eq_left h₀,
      show (t-γ*η)^2+S.width*γ*(t-γ*η)-t^2-γ*t*(S.width-2*η) =
        γ^2*(η^2-S.width*η) by ring,abs_mul,abs_of_nonneg (sq_nonneg γ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg γ)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sq_nonneg η),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hη _
    rw [abs_mul,abs_of_pos hW]
    exact mul_le_mul_of_nonneg_left hη hW.le
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη) hg.le
  have h₂ : t ≤ γ*B := by linarith only [h₀,h₁]
  rw [max_eq_right h₀,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₀ ht.le,
      mul_le_mul_of_nonneg_left h₂ (mul_pos hW hg).le,sq_nonneg (γ*B),sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,sq_nonneg (t-γ*B),
    mul_pos (mul_pos hW hg) ht,mul_nonneg (mul_nonneg (sq_nonneg γ) hW.le) hB]

theorem compact_model (hA : IsCompact A) (γ η t : ℝ) : IsCompact (model A γ η t) := by
  by_cases ht : 0≤t-γ*η
  · have he : model A γ η t = LB.Patch.splitE.symm '' ((t-γ*η) • A + PX.vertical γ) := by
      ext q
      constructor
      · intro h
        exact ⟨_,h.2,MeasurableEquiv.symm_apply_apply _ _⟩
      rintro ⟨u,hu,rfl⟩
      exact ⟨ht,by rwa [MeasurableEquiv.apply_symm_apply]⟩
    have hf : Continuous (LB.Patch.splitE.symm : KG.E → E) := by
      have he : (LB.Patch.splitE.symm : KG.E → E) = fun y => point y.1 y.2 :=
        funext fun _ => split_inv _ _
      rw [he]
      fun_prop
    rw [he]
    exact ((hA.smul _).add (isCompact_singleton.prod isCompact_Icc)).image hf
  have he : model A γ η t=∅ := Set.eq_empty_of_forall_not_mem fun _ h => ht h.1
  rw [he]
  exact isCompact_empty

end Planar.XR
