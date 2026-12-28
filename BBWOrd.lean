import QDTranslation
import BATLower
import BBXBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c b u a r R P y t d C : ℝ} {A K U W : Set (Space n)}
  {D : ℕ → ℝ} {L : ℕ → Set (Space n)} {X : ℕ → ℝ → Set (Space n)}
  {k B : ℕ → ℝ → ℝ} {ι : Type*} [Fintype ι]

def plain (n : ℕ) (s c R P y : ℝ) :=
  w n s y*(|R*(T s y)⁻¹-P|+c*(R*(T s y)⁻¹-P))

theorem plain_price (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (R P : ℝ) :
    IntegrableOn (plain n s c R P) (Ioi 0) ∧
    BBX.ordinary n s c R * FG.J n s 0 ≤ ∫ y in Ioi 0, plain n s c R P y := by
  let u := P-q n s*R
  have he : plain n s c R P = fun y =>
      w n s y * |((T s y)⁻¹-q n s)*R-u| +
      c*((w n s y*(T s y)⁻¹)*R-w n s y*P) := by
    ext y
    have hh : ((T s y)⁻¹-q n s)*R-u=R*(T s y)⁻¹-P := by unfold u; ring
    rw [plain,hh]
    ring
  have h₁ := fee_height_int hn hs R u
  have h₂ := (mean_int hn hs).mul_const R
  have h₃ := (w_int hs).mul_const P
  have h₄ := (h₂.sub h₃).const_mul c
  rw [he]
  refine ⟨h₁.add h₄,?_⟩
  erw [integral_add h₁ h₄,fee_integral hs,integral_const_mul,integral_sub h₂ h₃,
    integral_mul_const,integral_mul_const,mean_integral hn hs,mass]
  have hi : BBX.ordinary n s c R+c*u≤fee n s R u := by
    unfold BBX.ordinary
    rcases le_total 0 R with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero]
      linarith only [fee_test_le hn hs (YJ.flip hc) R u]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_mul,zero_add]
    have hh := fee_test_le hn hs hc (-R) (-u)
    rw [fee_neg] at hh
    linarith only [hh]
  have hq := mul_le_mul_of_nonneg_right hi (FG.J_pos hs).le
  unfold u at hq ⊢
  linarith only [hq]

theorem plain_limit (ha : IsCompact A) (hd : ∀ j, 0<D j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hp : Tendsto (fun j => probe A K (L j) (D j) 1) atTop (𝓝 P))
    (hy : 0<y) (c : ℝ)
    (hu : ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : Tendsto (fun j => probe A K (X j y) (D j) 1) atTop (𝓝 (R*(T s y)⁻¹)))
    (ht : Tendsto (fun j => k j y) atTop (𝓝 1)) :
    ∀ l : ℝ, l < plain n s c R P y →
      ∀ᶠ j in atTop, l≤k j y*(w n s y*tested A (X j y) (L j) c/D j) := by
  have hv := hx.sub hp
  have hl := ht.mul ((hv.abs.add (hv.const_mul c)).const_mul (w n s y))
  rw [one_mul] at hl
  intro l h
  filter_upwards [hl.eventually_const_lt h,hw,hu,ht.eventually_const_lt zero_lt_one]
    with j hj hW hU hpos
  apply le_trans hj.le
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (w_pos n s hy).le
  simp only [probe,one_smul,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (hd j),
    ←mul_div_assoc,←add_div,tested]
  apply div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (hd j).le
  exact QD.volume_delta (ha.inter hU) (ha.inter hW.1)

end Planar.BBW
