import FLSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

open CX

theorem lift_mass (hf : Law s f) : (∫ y in Ioi (0:ℝ), V.lift f y) = 1 := by
  letI := hf.sampling_prob
  rw [← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (f:=V.lift f) (s:=Ici (0:ℝ)) (μ:=volume)
    (fun y hy => p_zero (info_nn hf) (lt_of_not_ge hy))).trans (p_mass _ (info_meas hf))

theorem ratio (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    AntitoneOn (fun y => V.lift f y / ref n s y) (Ioi 0) := by
  obtain ⟨_,hF,ht⟩ := info_arc hf hn
  intro x hx y hy hxy
  simp only [ref_eq hs (show 0 < x from hx),ref_eq hs (show 0 < y from hy)]
  exact ratio_antitone hs hF ht hx hy hxy

theorem pressure_cross (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ t > 0, TD.dist s f =
      pressure f (M f * Real.exp (-t)) - Flat.small n s 0 t := by
  obtain ⟨t,ht,he⟩ := TD.crossing hf hn hs
  have hh : V.lift f t = ref n s t := by
    rw [V.lift,ref_eq hs ht,reference_density hs ht,p,tilt_info hf,he]
  have hr := ratio hf hn hs
  have h₁ : ∀ y ∈ Ioc (0:ℝ) t, 0 ≤ V.lift f y - ref n s y := by
    intro y hy
    have h := hr hy.1 ht hy.2
    dsimp only at h
    rw [hh,div_self (ref_pos hs ht).ne', one_le_div (ref_pos hs hy.1)] at h
    exact sub_nonneg.mpr h
  have h₂ : ∀ y ∈ Ioi t, V.lift f y - ref n s y ≤ 0 := by
    intro y hy
    have hp := lt_trans ht hy
    have h := hr ht hp (le_of_lt hy)
    dsimp only at h
    rw [hh,div_self (ref_pos hs ht).ne', div_le_one (ref_pos hs hp)] at h
    exact sub_nonpos.mpr h
  have hi := V.lift_int hf
  have hj := (Flat.ref_stats hs).1
  have hz : (∫ y in Ioi (0:ℝ), V.lift f y - ref n s y) = 0 := by
    rw [integral_sub hi.integrable hj.integrable,lift_mass hf,(Flat.ref_stats hs).2.1,sub_self]
  refine ⟨t,ht,?_⟩
  rw [← tv_law hf hn hs,pressure_lift hf ht,Flat.small,V.tv]
  simp only [pow_zero,mul_one]
  rw [← integral_sub (hi.mono_set Ioc_subset_Ioi_self).integrable
    (hj.mono_set Ioc_subset_Ioi_self).integrable]
  exact (Flat.signed_exact (G:=fun y => V.lift f y - ref n s y) (hi.sub hj) hz ht.le h₁ h₂).symm

end Planar.FL

