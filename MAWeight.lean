import MAGlobal

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


def weight (L : Op n) := (Real.sqrt (1+hs2 L/2))⁻¹

theorem weight_cont : Continuous (weight (n:=n)) := by
  refine (continuous_const.add (hs2_cont.div_const _)).sqrt.inv₀ ?_
  intro L
  have := hs2_nonneg L
  positivity

theorem weight_loss (L : Op n) : 0 ≤ 1-weight L ∧ 1-weight L ≤ hs2 L/2 := by
  let a := Real.sqrt (1+hs2 L/2)
  have hp := hs2_nonneg L
  have ha : 1 ≤ a := by
    unfold a
    exact Real.one_le_sqrt.mpr (by linarith only [hp])
  have ha' := zero_lt_one.trans_le ha
  have hq : a^2 = 1 + hs2 L/2 := Real.sq_sqrt (by positivity)
  change 0 ≤ 1-a⁻¹ ∧ 1-a⁻¹ ≤ hs2 L/2
  refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ ha),?_⟩
  have hh : 1-a⁻¹ ≤ a-1 := by
    apply le_of_mul_le_mul_right _ ha'
    rw [sub_mul,inv_mul_cancel₀ ha'.ne']
    linarith only [sq_nonneg (a-1)]
  exact hh.trans (by linarith only [hq,sq_nonneg (a-1),ha])

theorem hs2_weight (L : Op n) : hs2 (weight L • L) = cost L := by
  have := hs2_nonneg L
  rw [hs2_smul,weight,inv_pow,Real.sq_sqrt (by positivity),← div_eq_inv_mul,cost]

def adjusted (X : Space n → Space n) (δ : ℝ) (x : Space n) :=
  δ⁻¹ • (weight (strain X x) • strain X x)

theorem adjusted_meas (X : Space n → Space n) (δ : ℝ) : Measurable (adjusted X δ) :=
  measurable_const.smul ((weight_cont.measurable.comp (strain_meas X)).smul (strain_meas X))

variable {δ D : ℝ}

theorem Transport.adjusted_energy (h : Transport A C X Y) (hδ : 0 < δ)
    (he : volume.real C-1 ≤ D*δ^2) :
    IntegrableOn (fun x => hs2 (adjusted X δ x)) C ∧
      (∫ x in C, hs2 (adjusted X δ x)) ≤ 2*D := by
  simp only [adjusted,hs2_smul (δ⁻¹),hs2_weight,integral_const_mul]
  exact ⟨h.cost_integral.1.integrable.const_mul _,
    scaled_square hδ h.cost_integral.2 (by norm_num) he⟩

private theorem norm_gain {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : H) {a : ℝ} (ha : 0 ≤ 1-a) (hδ : 0 < δ) :
    ‖δ⁻¹ • L - δ⁻¹ • (a • L)‖ = δ⁻¹*((1-a)*‖L‖) := by
  have he : L-a • L = (1-a) • L := by rw [sub_smul,one_smul]
  rw [← smul_sub,he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ),abs_of_nonneg ha]

theorem Transport.adjusted_bound (h : Transport A C X Y) (w : Space n) (hδ : 0 < δ) :
    ∀ᵐ x, ‖fderiv ℝ (scaled X w δ) x - adjusted X δ x‖ ≤
      (δ⁻¹*n)*(gap X x)^2 := by
  filter_upwards [h.lx.ae_differentiableAt (μ:=volume),h.loss] with x hx hy
  have hd := ((hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub_const w).const_smul δ⁻¹
  have he : fderiv ℝ (scaled X w δ) x = δ⁻¹ • strain X x := hd.fderiv
  let L := strain X x
  have hg : ‖L‖ ≤ 2 := by
    have hz : (‖L‖)^2/2 ≤ deficit X Y x := hy.1
    nlinarith only [hz,hy.2]
  have hh : (1-weight L)*‖L‖ ≤ n*‖L‖^2 := by
    refine (mul_le_mul (weight_loss L).2 hg (norm_nonneg _)
      (div_nonneg (hs2_nonneg L) (by norm_num))).trans ?_
    rw [div_mul_cancel₀ _ (two_ne_zero)]
    exact hs2_op L
  rw [he,adjusted]
  exact (norm_gain L (weight_loss _).1 hδ).trans_le
    ((mul_le_mul_of_nonneg_left hh (inv_pos.mpr hδ).le).trans_eq (mul_assoc _ _ _).symm)

end Planar.LV

