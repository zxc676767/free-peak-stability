import OKTrapezoid
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}
namespace Median
theorem dg_strict (hx : 0<x) : 0<G x := by
  have hl : 0<G 1 := by
    norm_num [G,P]
    have h : Real.exp 2 < 10 := by
      have h := pow_le_pow_left₀ (by norm_num : 0≤-(1/5:ℝ)+1)
        (Real.add_one_le_exp (-(1/5:ℝ))) 10
      rw [← Real.exp_nat_mul,show (↑(10:ℕ):ℝ)* -(1/5) = -2 by norm_num,Real.exp_neg,
        le_inv_comm₀ (by norm_num) (by positivity)] at h
      exact h.trans_lt (by norm_num)
    linarith only [(Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<10)).mpr h]
  apply lt_of_lt_of_le hl
  rcases le_total 1 x with h|h
  · have hm : MonotoneOn G (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=H) (convex_Ici _)
        (fun y hy => (dg (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
        (fun y hy => (dg (lt_of_lt_of_le zero_lt_one (interior_subset hy))).hasDerivWithinAt)
      intro y hy
      have hy' : 1≤y := interior_subset hy
      have : 0<y := lt_of_lt_of_le zero_lt_one hy'
      unfold H
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hy') (by positivity)) (by positivity)
    exact hm (left_mem_Ici) h h
  have hm : AntitoneOn G (Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=H) (convex_Ioc _ _)
      (fun y hy => (dg hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (dg (interior_subset hy).1).hasDerivWithinAt)
    intro y hy
    obtain ⟨h₁,h₂⟩ := show y ∈ Ioc (0:ℝ) 1 from interior_subset hy
    unfold H
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) (by positivity)) (by positivity)
  exact hm ⟨hx,h⟩ ⟨zero_lt_one,le_rfl⟩ h


theorem strict_sign : StrictMonoOn F (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f':=G) (convex_Ioi _)
    (fun _ hx => (df hx).continuousAt.continuousWithinAt)
    (fun _ hx => (df (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => dg_strict (interior_subset hx))

theorem strict_cutoff (hs : 0<1+2*s) : ∃ t, 0<t ∧ Z s t = 1 ∧
    Real.exp (-s*t)=1/(1+2*s) ∧
    1/2 < Real.exp (-t)*P (1+2*s)/(1+2*s)^2 := by
  by_cases h : s=0
  · subst s
    refine ⟨2,by norm_num,by norm_num [Z,T],by norm_num,?_⟩
    have hh := dg_strict zero_lt_one
    norm_num [G,P] at hh
    have he : Real.exp 2 < 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
    norm_num [P, Real.exp_neg]
    have hi := one_div_lt_one_div_of_lt (Real.exp_pos 2) he
    rw [one_div,one_div] at hi
    linarith
  let a := 1+2*s
  have ha : 0<a := hs
  have hp : 0<P a := by unfold P; positivity
  let u := Real.log a/s
  have hu : s*u = Real.log a := mul_div_cancel₀ _ h
  have he : Real.exp (-s*u)=1/a := by
    rw [neg_mul,hu,Real.exp_neg,Real.exp_log ha,one_div]
  have hz : Z s u = 1 := by
    rw [Z,T,if_neg h,he]
    unfold a
    field_simp
    ring
  refine ⟨u,?_,hz,he,?_⟩
  · by_contra! h'
    have hm := (T_strict s).monotone h'
    have hz' : T s 0=0 := by simp [T]
    rw [hz'] at hm
    rw [Z] at hz
    linarith only [hz,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(1+2*s)/2) hm]
  have hf : F a=(a-1)*(Real.log (2*P a)-2*Real.log a-u) := by
    unfold F
    have h' : (a-1)*u = 2*Real.log a := by
      change (1+2*s-1)*u = _
      linarith
    linarith
  have h₀ : F 1=0 := by simp [F]
  have hf' : 0 < Real.log (2*P a)-2*Real.log a-u := by
    rcases lt_trichotomy a 1 with hl|hl|hl
    · exact lt_of_not_ge (fun hn => by
        have hlt := strict_sign (mem_Ioi.mpr ha) (mem_Ioi.mpr zero_lt_one) hl
        linarith only [hlt,hf,h₀,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) hn])
    · unfold a at hl; exact (h (by linarith)).elim
    exact lt_of_not_ge (fun hn => by
      have hlt := strict_sign (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr ha) hl
      linarith only [hlt,hf,h₀,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) hn])
  have hb : a^2 < Real.exp (-u)*(2*P a) := by
    have hl := Real.exp_lt_exp.mpr
      (show Real.log a + Real.log a < -u+Real.log (2*P a) by linarith only [hf'])
    rwa [Real.exp_add,Real.exp_add,Real.exp_log ha,Real.exp_log (by positivity),← sq] at hl
  change 1/2 < Real.exp (-u)*P a/a^2
  exact (lt_div_iff₀ (by positivity : 0<a^2)).mpr (by linear_combination hb / 2)

end Median
theorem strict_Z (hs : 0<1+2*s) :
    (∫ x in {x | Z s x < 1}, Z s x ∂ν s) < 1/2 := by
  obtain ⟨t,ht,hz,he,hl⟩ := Median.strict_cutoff hs
  rw [← Median.value hs hz he] at hl
  have hh : (∫ x in Ioi t, Z s x ∂ν s) = ∫ x, pdf s (t+x)*Z s (t+x) ∂pos := by
    rw [← integral_indicator measurableSet_Ioi,ν_integral]
    unfold pos JW.pos
    rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ t,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0<x
    · simp [indicator,h,ht.trans (lt_add_of_pos_right t h)]
    simp [indicator,h]
  rw [← hh] at hl
  apply lt_of_le_of_lt (b:=∫ x in (Ioi t)ᶜ, Z s x ∂ν s)
  · apply setIntegral_mono_set (Z_int hs).integrableOn
      (ae_restrict_of_ae ((Z_pos hs).mono (fun x h => h.le)))
    apply Eventually.of_forall
    intro x hx h
    have hy : Z s t ≤ Z s x := mul_le_mul_of_nonneg_left
      ((T_strict s).monotone (show t≤x from le_of_lt h)) (by positivity)
    exact not_lt_of_ge (hz ▸ hy : 1 ≤ Z s x) hx
  linarith only [hl,integral_add_compl measurableSet_Ioi (Z_int hs) (s:=Ioi t),Z_mass hs]


end Planar.LB
