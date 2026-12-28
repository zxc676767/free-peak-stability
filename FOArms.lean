import FORadii
import FOGap
import FOMatch

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

variable {R : ℝ → ℝ}

theorem arm_error_int (hf : Law 0 f) (hR : MT.Adm (Ioi 0) R)
    (hr : ∀ y > 0, R y ≤ BP.radius 0 f y) (a u : ℝ) :
    IntegrableOn (fun y => Real.exp (-y)*|R y-(a+u*y)|) (Ioi (0:ℝ)) := by
  have hc : ContinuousOn R (Ioi 0) := by
    simpa only [isOpen_Ioi.interior_eq] using hR.conc.continuousOn_interior
  have hc' : ContinuousOn (fun y => Real.exp (-y)*R y) (Ioi (0:ℝ)) :=
    ContinuousOn.mul (by fun_prop) hc
  have hi : IntegrableOn (fun y => Real.exp (-y)*R y) (Ioi (0:ℝ)) := by
    apply (pR_mass hf one_pos).1.integrable.mono' (hc'.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hR.nn _ hy)),pR,pow_one,
      show T 0 y = y by simp [T]]
    exact mul_le_mul_of_nonneg_left (hr y hy) (Real.exp_pos _).le
  apply (hi.integrable.sub (line_int a u).integrable).abs.congr
  filter_upwards with y
  simp only [Pi.sub_apply,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]

/-- In one dimension the two level arms are admissible concave profiles.
Any normalized pair of nonnegative affine arms with positive total slope
is realized by a capped gauge, including one-sided gauges. -/
theorem arms (hf : Law 0 f) :
    ∃ R S : ℝ → ℝ, MT.Adm (Ioi 0) R ∧ MT.Adm (Ioi 0) S ∧
      (∀ y > 0, R y + S y = BP.radius 0 f y) ∧
      ∀ a b u v : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → a+b+u+v=1 → 0<u+v →
      ∃ g : Space 1 → ℝ, Law 0 g ∧ ProfileOf g (BP.high 0 ((a+b)/(u+v))) ∧ M g = M f ∧
        BL.tv f g = (∫ y in Ioi (0:ℝ), Real.exp (-y)*|R y-(a+u*y)|)/2 +
          (∫ y in Ioi (0:ℝ), Real.exp (-y)*|S y-(b+v*y)|)/2 := by
  obtain ⟨z,hz⟩ := hf.attained
  have hl := left_adm hf hz
  have hr := right_adm hf hz
  have hs (y : ℝ) (hy : 0 < y) := sum_radius hf hz hy
  refine ⟨left f z,right f z,hl,hr,hs,?_⟩
  intro a b u v ha hb hu hv ht h
  obtain ⟨g,hg,hp,hM,he⟩ := fitted hf.M_eq.1 z ha hb hu hv ht h
  have hi := arm_error_int hf hl (fun y hy =>
    (le_add_of_nonneg_right (hr.nn y hy)).trans_eq (hs y hy)) a u
  have hj := arm_error_int hf hr (fun y hy =>
    (le_add_of_nonneg_left (hl.nn y hy)).trans_eq (hs y hy)) b v
  refine ⟨g,hg,hp,hM,?_⟩
  rw [(TD.layer_tv hf hg hM.symm).2,← add_div,← integral_add hi.integrable hj.integrable,
    one_div,← div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact band_gap hf hM (band_level hf z hy) (he y hy) (hl.nn y hy) (hr.nn y hy)
    (add_nonneg ha (mul_nonneg hu (le_of_lt hy))) (add_nonneg hb (mul_nonneg hv (le_of_lt hy)))

end Planar.FO
