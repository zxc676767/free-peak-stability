import VFreeScale

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Free
open BP Ref ND Dimension
variable {n : ℕ} {s c d R : ℝ} {f g : Space n → ℝ}
  {z : Space n} {K : Set (Space n)}


/-- Normalized gauge obtained by extending the flat profile down to zero radius. -/
structure Approx (s c : ℝ) (f g : Space n → ℝ) : Prop where
  src : Law s f
  profile : BL.ProfileOf f (BP.high s c)
  law : Law s g
  mean : BL.mean g = Center.mu n s
  peak : M g = (1-lost n s c) * M f * Real.exp (BP.time (-s) c)
  clip : ∀ x, (1-lost n s c)*f x = min ((1-lost n s c)*M f) (g x)

private theorem clip (hf : Law s f) (hd : 0 < d) (hr : 0 < R)
    (hk : PR.Solid K) (h₀ : 0 ∈ K)
    (he : ∀ t > 0, level f t = BL.shell K z (BP.high s (T (-s) d) t)) :
    ∀ x, R*f x = min (R*M f)
      (TD.gauge s (R*M f*Real.exp d) (dilate K 0 (Real.exp (s*d))) z x) := by
  let g := TD.gauge s (R*M f*Real.exp d) (dilate K 0 (Real.exp (s*d))) z
  have hm := mul_pos hr hf.M_eq.1
  have hg := mul_pos hm (Real.exp_pos d)
  have h₁ : 0 ∈ dilate K 0 (Real.exp (s*d)) := ⟨0,h₀,by simp [hom]⟩
  have hK := hk.dilation (0:Space n) (Real.exp_pos (s*d))
  have hh : (fun x => R*f x) = (fun x => min (R*M f) (g x)) := by
    refine BL.level_ext hm (fun x => ⟨mul_nonneg hr.le (hf.nonneg x),
      mul_le_mul_of_nonneg_left (hf.M_eq.2 x) hr.le⟩)
      (fun x => ⟨le_min hm.le (TD.bounds hg s _ _ x).1,min_le_left _ _⟩) ?_
    intro t ht x
    have ht' : R*M f*Real.exp (-t) ≤ R*M f :=
      mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have ha : R*M f*Real.exp (-t) = R*M f*Real.exp d*Real.exp (-(d+t)) := by
      rw [mul_assoc _ (Real.exp d),← Real.exp_add,show d+ -(d+t) = -t by ring]
    rw [le_min_iff,and_iff_right ht',mul_assoc,show R * (M f * Real.exp (-t)) ≤ R * f x ↔ M f * Real.exp (-t) ≤ f x from
      ⟨fun h => le_of_mul_le_mul_left h hr, fun h => mul_le_mul_of_nonneg_left h hr.le⟩]
    change x ∈ level f t ↔ _
    unfold g
    rw [he t ht,← mul_assoc,ha,TD.level_gauge hg hK h₁ (add_pos hd ht),shell_scale]
  exact fun x => congrFun hh x

theorem exists_approx (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hc : c ∈ BP.interval (-s)) (hp : BL.ProfileOf f (BP.high s c)) :
    ∃ g, Approx s c f g := by
  let d := BP.time (-s) c
  let R := Flat.retain n s d
  have hd : 0 < d := MT.time_pos hc
  have hr : 0 < R := (Flat.ratio_density hs hd).1
  have he : T (-s) d = c := T_time hc
  have h := (PR.upper_profile_iff hf hn hc.1.le).mp hp
  have hv := (BL.model_volume hf (high_arc s hc.1.le) h).2
  obtain ⟨z,K,hk,h₀,h₁⟩ := h
  have hz := hv K z hk h₁
  have hk' := hk.dilation (0:Space n) (Real.exp_pos (s*d))
  have h₀' : 0 ∈ dilate K 0 (Real.exp (s*d)) := ⟨0,h₀,by simp [hom]⟩
  have hvol : R*M f*Real.exp d * volume.real (dilate K 0 (Real.exp (s*d))) *
      moment n (T s) 0 = 1 := by
    rw [show volume.real (dilate K 0 (Real.exp (s*d))) =
      Real.exp (s*d)^n * volume.real K from area_dilate K 0 (Real.exp_pos _).le]
    have ht := mass_scale hs hd
    rw [he] at ht
    rw [← ht] at hz
    unfold R
    linarith only [hz]
  obtain ⟨hg,hm,ha⟩ := TD.gauge_law hn hs (mul_pos (mul_pos hr hf.M_eq.1) (Real.exp_pos d))
    hk' h₀' hvol z
  refine ⟨_,hf,hp,hg,ha,hm,clip hf hd hr hk h₀ ?_⟩
  rw [he];exact h₁

end Planar.V.Free
