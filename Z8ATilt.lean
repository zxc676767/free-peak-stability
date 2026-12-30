import Z8APrim
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


def wf (a b d u : ℝ) := b + d * Z8C.cap a u

theorem wf_meas (a b d : ℝ) : Measurable (wf a b d) :=
  measurable_const.add (measurable_const.mul (Z8C.cap_meas _))

theorem wf_val (ha : 0 < a) (hu : u ∈ Ioc 0 (Real.exp (-a))) (b d : ℝ) :
    wf a b d u = b := by
  have he := (Real.log_le_iff_le_exp hu.1).mpr hu.2
  rw [wf,Z8C.cap,max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) ha.le),
    mul_zero,add_zero]

theorem wf_hi (ha : 0 < a) (hu : Real.exp (-a) < u) (b d : ℝ) :
    Real.exp (wf a b d u) = efun a b d u := by
  have he := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hu)).mpr hu
  rw [wf,Z8C.cap,max_eq_left (div_nonneg (by linarith only [he]) ha.le)]
  rfl

theorem wf_iff (ha : 0 < a) (hd : 0 < d) (hy : y ∈ Ico (0:ℝ) 1) (b : ℝ) :
    {u | wf a b d u ≤ b+d*y} ∩ Ioo (0:ℝ) 1 = Ioc 0 (Real.exp (a*(y-1))) := by
  ext u
  have he : Real.exp (a*(y-1)) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg ha (sub_neg.mpr hy.2))
  by_cases hu : 0 < u
  · have h : wf a b d u ≤ b+d*y ↔ u ≤ Real.exp (a*(y-1)) := by
      rw [wf,add_le_add_iff_left,mul_le_mul_iff_of_pos_left hd,Z8C.cap,max_le_iff,
         and_iff_left hy.1,div_le_iff₀ ha,← Real.log_le_iff_le_exp hu]
      constructor <;> intro h <;> linarith only [h]
    simp only [mem_inter_iff,mem_setOf,mem_Ioo,mem_Ioc,hu,true_and,h]
    exact and_iff_left_of_imp (fun h => h.trans_lt he)
  simp [hu]

theorem wf_tilt (ha : 0 < a) (hd : 0 < d) (hy : y ∈ Ico (0:ℝ) 1) (b : ℝ) :
    tilt unitM (wf a b d) (b+d*y) =
      Real.exp (b-a)/(a+d) * (d + a * Real.exp ((a+d)*y)) := by
  let q := Real.exp (-a)
  let r := Real.exp (a*(y-1))
  have hq : 0 < q := Real.exp_pos _
  have hr : q ≤ r := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le hy.1])
  have m := (wf_meas a b d).exp
  let F := fun x => Real.exp (wf a b d x)
  have i : IntegrableOn F (Ioc 0 r) := by
    have i₀ : IntegrableOn (fun _ => Real.exp (b+d*y)) (Ioc 0 r) := integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    apply i₀.mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change x ∈ Ioc 0 (Real.exp (a*(y-1))) at hx
    rw [← wf_iff ha hd hy b] at hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx.1
  have i₁ := i.mono_set (Ioc_subset_Ioc le_rfl hr)
  have i₂ := i.mono_set (Ioc_subset_Ioc hq.le le_rfl)
  have h₁ : (∫ u in Ioc 0 q, F u) = q * Real.exp b := by
    trans ∫ _u in Ioc 0 q, Real.exp b
    · exact setIntegral_congr_fun measurableSet_Ioc fun u hu => congrArg Real.exp (wf_val ha hu b d)
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hq.le,sub_zero]
  have h₂ : (∫ u in Ioc q r, F u) = ∫ u in Ioc q r, efun a b d u :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu => wf_hi ha hu.1 b d
  rw [tilt,unitM,Measure.restrict_restrict (measurableSet_le (wf_meas _ _ _) measurable_const),
    wf_iff ha hd hy b]
  change (∫ u in Ioc 0 r,F u) = _
  rw [← Ioc_union_Ioc_eq_Ioc hq.le hr, setIntegral_union
    (disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy.1)) measurableSet_Ioc i₁ i₂,h₁,h₂]
  dsimp only [q,r]
  rw [prim ha hd hy.1 b,← Real.exp_add,show -a+b=b-a by ring]
  field_simp
  ring

end Planar.Z8A