import QLCube
import QLRadius

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

theorem fiber {g : X k → ℝ≥0∞} (hg : Measurable g) (hD : 0 < D) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (density k D (x,y)) * g (x,y) =
      (band D).indicator (fun t => ENNReal.ofReal (2*D*weight D t/t) *
        ∫⁻ y, g (t,t • y) ∂Center.cube k) x := by
  by_cases hx : x ∈ band D
  · rw [indicator_of_mem hx]
    obtain ⟨⟨hp,_⟩,hw⟩ := (mem_band hD).mp hx
    have hm : Measurable (fun y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
    have hchange : (∫⁻ y, g (x,x • y) ∂Center.cube k) =
        ENNReal.ofReal ((x^k)⁻¹) * ∫⁻ y in box k x, g (x,y) := by
      rw [← lintegral_map hm (show Measurable (fun y : Fin k → ℝ => x • y) by fun_prop),
        scaled_cube k hp,lintegral_smul_measure,smul_eq_mul]
    rw [hchange,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul _ hm,← lintegral_indicator (box_meas k x)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ box k x
    · rw [indicator_of_mem hy,density,if_pos ((mem_body (x:=(x,y)) hD).mpr ⟨hx,hy⟩)]
      dsimp only
      rw [pow_succ]
      congr 2
      field_simp
      ring
    have h : (x,y) ∉ body k D := fun H => hy ((mem_body hD).mp H).2
    rw [indicator_of_not_mem hy,density,if_neg h,ENNReal.ofReal_zero,zero_mul]
  rw [indicator_of_not_mem hx]
  have he (y : Fin k → ℝ) : (x,y) ∉ body k D := fun H => hx ((mem_body hD).mp H).1
  simp [density,he]

theorem push (k : ℕ) (hD : 0 < D) :
    (CX.noise.prod (Center.cube k)).map (block k D) =
      volume.withDensity (fun x => ENNReal.ofReal (density k D x)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm := (density_meas k D).ennreal_ofReal
  rw [lintegral_map hg (block_cont _ _).measurable,
    lintegral_prod (fun a => g (block k D a)) (hg.comp (block_cont k D).measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hg,Measure.volume_eq_prod,
    lintegral_prod ((fun x => ENNReal.ofReal (density k D x)) * g) (hm.mul hg).aemeasurable]
  simp only [Pi.mul_apply,fiber hg hD]
  rw [lintegral_indicator (show MeasurableSet (band D) from measurableSet_Ioc)]
  exact scale_integral hD (fun t => ∫⁻ y, g (t,t • y) ∂Center.cube k)

end Planar.QL
