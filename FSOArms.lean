import FSOMatch
import FSORadii
import FSOGap

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}

variable {R : ℝ → ℝ}

theorem arm_error_int (hf : Law s f) (hs : 0 < 1+s) (hR : MT.Adm (interval s) R)
    (hr : ∀ y ∈ interval s, R y ≤ BP.radius s f y) (a u : ℝ) :
    IntegrableOn (fun y => Real.exp (-y)*|R (T s y)-(a+u*T s y)|) (Ioi (0:ℝ)) := by
  have hc : ContinuousOn (fun y => R (T s y)) (Ioi 0) :=
    (hR.cont (MT.domain s)).comp (T_continuous s).continuousOn (fun _ hy => PR.time_mem s hy)
  have hc' : ContinuousOn (fun y => Real.exp (-y)*R (T s y)) (Ioi (0:ℝ)) :=
    ContinuousOn.mul (by fun_prop) hc
  have hi : IntegrableOn (fun y => Real.exp (-y)*R (T s y)) (Ioi (0:ℝ)) := by
    apply (pR_mass hf one_pos).1.integrable.mono' (hc'.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hR.nn _ (PR.time_mem s hy))),pR,pow_one]
    exact mul_le_mul_of_nonneg_left (hr _ (PR.time_mem s hy)) (Real.exp_pos _).le
  apply (hi.integrable.sub (line_int hs a u).integrable).abs.congr
  filter_upwards with y
  simp only [Pi.sub_apply,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]

/-- The arm decomposition and exact total-variation identity, valid also for
asymmetric intervals and zero-length plateaux. -/
theorem arms (hf : Law s f) (hs : 0 < 1+s) :
    ∃ R S : ℝ → ℝ, MT.Adm (interval s) R ∧ MT.Adm (interval s) S ∧
      (∀ t ∈ interval s, R t + S t = BP.radius s f t) ∧
      ∀ a b u v : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → a+b+(u+v)/(1+s)=1 → 0<u+v →
      ∃ g : Space 1 → ℝ, Law s g ∧ ProfileOf g (BP.high s ((a+b)/(u+v))) ∧ M g = M f ∧
        BL.tv f g = (∫ y in Ioi (0:ℝ), Real.exp (-y)*|R (T s y)-(a+u*T s y)|)/2 +
          (∫ y in Ioi (0:ℝ), Real.exp (-y)*|S (T s y)-(b+v*T s y)|)/2 := by
  obtain ⟨z,hz⟩ := hf.attained
  have hl := left_adm hf hz
  have hr := right_adm hf hz
  have ht (t : ℝ) (hy : t ∈ interval s) := sum_radius hf hz hy
  refine ⟨left f z ∘ time s,right f z ∘ time s,hl,hr,ht,?_⟩
  intro a b u v ha hb hu hv heq h
  obtain ⟨g,hg,hp,hM,he⟩ := fitted hs hf.M_eq.1 z ha hb hu hv heq h
  have hi := arm_error_int hf hs hl (fun t hy =>
    (le_add_of_nonneg_right (hr.nn t hy)).trans_eq (ht t hy)) a u
  have hj := arm_error_int hf hs hr (fun t hy =>
    (le_add_of_nonneg_left (hl.nn t hy)).trans_eq (ht t hy)) b v
  refine ⟨g,hg,hp,hM,?_⟩
  rw [(TD.layer_tv hf hg hM.symm).2,← add_div,← integral_add hi.integrable hj.integrable,
    one_div,← div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hl' := hl.nn _ (PR.time_mem s hy)
  have hr' := hr.nn _ (PR.time_mem s hy)
  simp only [Function.comp_apply,time_T] at hl' hr' ⊢
  exact band_gap hf hM (band_level hf z hy) (he y hy) hl' hr'
    (add_nonneg ha (mul_nonneg hu (T_pos s hy).le)) (add_nonneg hb (mul_nonneg hv (T_pos s hy).le))

end Planar.FSO
