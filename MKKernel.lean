import MKPrimitive
import MKRolle

/-! The dual kernel is C² in the interior and both derivatives needed for Rolle are continuous up to zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

def H₁ (I : Set ℝ) (g : ℝ → ℝ) := tailInt (I.indicator g)

theorem zero_ext_int (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) :
    Integrable (I.indicator g) ∧ Integrable (fun t => I.indicator g t * t) := by
  have hm := hd.isOpen.measurableSet
  have h₀ : IntegrableOn g I := by
    refine hi.mono' (hg.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) hm] with t ht
    rw [Real.norm_eq_abs,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (hd.pos _ ht).le (abs_nonneg _))
  have h₁ : IntegrableOn (fun t => g t*t) I := by
    refine hi.mono' ((hg.mul (continuousOn_id' I)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) hm] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd.pos t ht),add_mul,one_mul,mul_comm]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have e : (fun t => I.indicator g t * t) = I.indicator (fun t => g t*t) := by
    ext t; simp [indicator]
  rw [e]
  exact ⟨(integrable_indicator_iff hm).mpr h₀,(integrable_indicator_iff hm).mpr h₁⟩

theorem zero_ext_cont (hd : Dom I) (hg : ContinuousOn g I) (hx : x ∈ I) :
    ContinuousAt (I.indicator g) x := by
  have hn := hd.isOpen.mem_nhds hx
  exact (hg.continuousAt hn).congr (show g =ᶠ[𝓝 x] I.indicator g by
    filter_upwards [hn] with t ht
    exact (indicator_of_mem ht _).symm)

theorem H_full (hd : Dom I) (g : ℝ → ℝ) :
    H I g = fun a => ∫ t, I.indicator g t * min t a := by
  ext a
  rw [H,← integral_indicator hd.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  simp [indicator]

theorem H_regular (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) :
    Regular I (H I g) (H₁ I g) ∧ Regular I (H₁ I g) (fun x => -g x) := by
  obtain ⟨h₀,h₁⟩ := zero_ext_int hd hg hi
  rw [H_full hd]
  refine ⟨⟨?_, fun _ ht => min_deriv h₀ h₁ (zero_ext_cont hd hg ht)⟩,
    ⟨tail_cont h₀,fun t ht => ?_⟩⟩
  · rw [min_split h₀ h₁]
    exact (head_cont h₁).add (continuous_id.mul (tail_cont h₀))
  · have h := tail_deriv h₀ (zero_ext_cont hd hg ht)
    rwa [indicator_of_mem ht] at h

theorem H_origin (hd : Dom I) (g : ℝ → ℝ) : H I g 0 = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [min_eq_right (hd.pos t ht).le,mul_zero]

theorem H₁_origin (hd : Dom I) (g : ℝ → ℝ) : H₁ I g 0 = ∫ t in I, g t := by
  rw [H₁,tailInt,integral_indicator hd.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (show I ⊆ Ioi 0 from fun t ht => hd.pos t ht)]

theorem H₁_end (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) : EndZero I (H₁ I g) := by
  refine ⟨tail_zero (zero_ext_int hd hg hi).1, fun a ha h => ?_⟩
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  exact indicator_of_not_mem (show t ∉ I from fun h' => h (hd.lower h' ha (le_of_lt ht))) _

end Planar.MT

