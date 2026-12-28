import YJResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YO
open Dimension ND NP NJ OP OQ BL HG QC YH
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n}

open YJ

theorem midpoint_cost (h : Motion K S H d F) (b e : ℝ) (x y : Space n) :
    QC.cost K F ((b+e)/2) ((2:ℝ)⁻¹ • (x+y)) ≤
      (QC.cost K F b x+QC.cost K F e y)/2 := by
  have hh (t : ℝ) (z : Space n) : QC.cost K F t z =
      ∫ ω, |YJ.residual K F t z ω| ∂σ n :=
    (sum_mass h t z).symm.trans (parts (residual_int h t z)).1
  simp only [hh]
  have hi := ((residual_int h b x).abs.add (residual_int h e y).abs)
  rw [←integral_add (residual_int h b x).abs (residual_int h e y).abs,←integral_div]
  refine integral_mono (residual_int h _ _).abs (hi.div_const _) ?_
  intro ω
  simp only [Pi.add_apply]
  rw [show YJ.residual K F ((b+e)/2) ((2:ℝ)⁻¹ • (x+y)) ω =
    (YJ.residual K F b x ω + YJ.residual K F e y ω)/2 by
     simp only [YJ.residual,map_smul,map_add,smul_eq_mul];ring,abs_div,abs_of_pos (show (0:ℝ)<2 from two_pos)]
  exact div_le_div_of_nonneg_right (abs_add_le ..) two_pos.le

theorem weight (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    (b e : ℝ) (x y : Space n) (hc : c∈Ioo (-1:ℝ) 1) :
    let L := fun v z => YJ.gain n s c (posMass K F v z) (negMass K F v z)
    L ((b+e)/2) ((2:ℝ)⁻¹ • (x+y)) ≤ (L b x+L e y)/2 := by
  intro L
  unfold L YJ.gain
  simp only [(masses h _ _).1,(masses h _ _).2]
  linarith only [mul_le_mul_of_nonneg_right (midpoint_cost h b e x y)
    (add_pos (price_pos h.pos hs hc) (price_pos h.pos hs (YJ.flip hc))).le]

theorem common (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    {e : ℝ} {y : Space n} (h₁ : fitScore s K F b x = joint s K F)
    (h₂ : fitScore s K F e y = joint s K F) :
    ∃ c ∈ Ioo (-1:ℝ) 1,
      YJ.gain n s c (posMass K F b x) (negMass K F b x) = fitScore s K F b x ∧
      YJ.gain n s c (posMass K F e y) (negMass K F e y) = fitScore s K F e y := by
  let m := (b+e)/2
  let z := (2:ℝ)⁻¹ • (x+y)
  obtain ⟨c,hc,he⟩ := balance_exists h.pos hs (plus_nn (σ n) (YJ.residual K F m z))
    (minus_nn (σ n) (YJ.residual K F m z))
  have hh : fitScore s K F m z = YJ.gain n s c (posMass K F m z) (negMass K F m z) :=
    score_eq h.pos hs (plus_nn _ _) (minus_nn _ _) hc he
  have ht := ((joint_le h hs m z).trans_eq hh).trans (weight h hs b e x y hc)
  have hu (v : ℝ) (w : Space n) :
      YJ.gain n s c (posMass K F v w) (negMass K F v w) ≤ fitScore s K F v w :=
    le_score h.pos hs (plus_nn _ _) (minus_nn _ _) hc
  refine ⟨c,hc,?_⟩
  constructor <;> linarith only [ht,hu b x,hu e y,h₁,h₂]

end Planar.YO
