import NBMedian
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
attribute [local instance] unit_prob
variable {s : ℝ} {F L : ℝ → ℝ} {A : ℝ → Set ℝ} {B : ℝ → Set (ℝ×ℝ)}

theorem strict_tilt (hs : 0<1+2*s) (hf : FG.QuantileData (ν s) (Z s) A F)
    (hl : FG.QuantileData (unit.prod (ν s)) (W s) B L) :
    F 0 < L 0 := by
  letI := ν_prob hs
  obtain ⟨b,hb,he⟩ := median_cost hl
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  let G := fun z : ℝ×ℝ => tilt (A 0) 0 z.2 * (1-W s z/b)
  let D := fun z : ℝ×ℝ => |1-W s z/b|
  have hG : G = fun z : ℝ×ℝ =>
      1 * tilt (A 0) 0 z.2 - (2*z.1)*(tilt (A 0) 0 z.2 * Z s z.2)/b := by
    ext z; unfold G W;ring
  have i₁ := (integrable_const (μ:=unit) (1:ℝ)).mul_prod
    (tilt_int (μ:=ν s) (hf.meas 0 h0) 0)
  have i₂ := twice_int.mul_prod (tilt_mul_int (hf.meas 0 h0) 0 hf.int)
  have iG : Integrable G (unit.prod (ν s)) := by rw [hG]; exact i₁.sub (i₂.div_const b)
  have iD : Integrable D (unit.prod (ν s)) :=
    ((integrable_const (1:ℝ)).sub (hl.int.div_const b)).abs
  have eG : (∫ z, G z ∂unit.prod (ν s)) = F 0 := by
    rw [hG,integral_sub i₁ (i₂.div_const b),integral_div,
        integral_prod_mul (fun _ : ℝ => (1:ℝ)) (tilt (A 0) 0),
        integral_prod_mul (fun r : ℝ => 2*r) (fun t => tilt (A 0) 0 t * Z s t),tilt_price hf h0,tilt_zero hf h0]
    simp
  have hle (z) : G z ≤ D z := by
    simpa [charge,G,D] using tilt_le (A 0) z.2 0 (1-W s z/b)
  change (∫ z, D z ∂unit.prod (ν s)) = L 0 at he
  apply lt_of_le_of_ne (eG ▸ he ▸ integral_mono iG iD hle : F 0 ≤ L 0)
  intro heq
  have hz : (fun z => D z - G z) =ᵐ[unit.prod (ν s)] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z => sub_nonneg.mpr (hle z)) (iD.sub iG)).mp
    rw [integral_sub iD iG,he,eG,heq,sub_self]
  have he' : ∀ᵐ z ∂(ν s).prod unit, D z.swap - G z.swap = 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz
  have ha : ∀ᵐ t ∂ν s, t ∈ A 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod he',Z_pos hs] with t ht ht'
    obtain ⟨r,_,hr,hg⟩ := tiny_point ht (div_pos hb (by positivity : 0<2*Z s t))
    have hw : 0<1-2*r*Z s t/b := sub_pos.mpr ((div_lt_one hb).mpr (by
      linarith only [(lt_div_iff₀ (by positivity : 0<2*Z s t)).mp hr]))
    by_cases hn : t ∈ A 0
    · exact hn
    change |1-2*r*Z s t/b| - tilt (A 0) 0 t * (1-2*r*Z s t/b) = 0 at hg
    rw [abs_of_pos hw,tilt_off (c:=0) hn] at hg
    linarith
  have hzt := tilt_zero hf h0
  have hh : (∫ t, tilt (A 0) 0 t * Z s t ∂ν s) = ∫ t, Z s t ∂ν s := by
    apply integral_congr_ae
    filter_upwards [ha] with t ht
    rw [tilt_on ht,sub_zero,one_mul]
  linarith [Z_mass hs]
end Planar.LB
