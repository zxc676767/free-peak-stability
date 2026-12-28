import JGBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem prefix_raw (h : k ≤ n) (a : ℝ) :
    ((raw n).restrict {x | S n x ≤ a}).map (take h) =
      (raw k).withDensity (fun x => ENNReal.ofReal (JH.F (n-k) (a-S k x))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ext A hA
  let B := {z : Vec k × Vec m | z.1 ∈ A ∧ S k z.1 + S m z.2 ≤ a}
  have hB : MeasurableSet B :=
    (measurable_fst hA).inter (measurableSet_le
      (((S_meas _).comp measurable_fst).add ((S_meas _).comp measurable_snd)) measurable_const)
  have hb : take h ⁻¹' A ∩ {x | S (k+m) x ≤ a} = cut k m ⁻¹' B := by
    ext x
    simp only [B,mem_inter_iff,mem_preimage,mem_setOf_eq,take_cast,S_cut]
  rw [Measure.map_apply (take_meas _) hA,Measure.restrict_apply ((take_meas _) hA),hb,
    ← Measure.map_apply (cut k m).measurable hB,(chart_cut k m).source.map_eq,
    Measure.prod_apply hB,withDensity_apply _ hA,← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simp only [B,preimage,mem_setOf_eq,hx,true_and,JH.F,Measure.real,ENNReal.ofReal_toReal
      (measure_ne_top _ _),le_sub_iff_add_le',add_comm (S m _)]
  · rw [indicator_of_not_mem hx]
    simp [B,preimage,hx]

theorem tail_mass (k m : ℕ) (a : ℝ) :
    (∫ x, JH.F m (a-S k x) ∂raw k) = JH.F (k+m) a := by
  have hm := prefix_raw (Nat.le_add_right k m) a
  rw [Nat.add_sub_cancel_left] at hm
  have hi : Integrable (fun x => JH.F m (a-S k x)) (raw k) :=
    (integrable_const (1:ℝ)).mono'
      (((F_mono _).measurable.comp (measurable_const.sub (S_meas _))).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ JH.F m (a-S k x) from measureReal_nonneg)]
        exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)
  have he := congrArg (fun μ : Measure (Vec k) => μ univ) hm
  dsimp only at he
  rw [Measure.map_apply (take_meas _) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => measureReal_nonneg)] at he
  change _ = (raw (k+m)).real {x | S (k+m) x ≤ a}
  rw [Measure.real,he,ENNReal.toReal_ofReal (integral_nonneg (f:=fun x => JH.F m (a-S k x)) (fun _ => measureReal_nonneg))]

end Planar.JG
