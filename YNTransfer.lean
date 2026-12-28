import YFExt
import YQResult
import YNIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YN
open Dimension ND NP NJ OQ OR HG BL Ref OX YR

variable {n : ℕ} {s b k J : ℝ} {G g : ℕ → Space n → ℝ} {D : ℕ → ℝ}
  {U : Dir n → ℝ} {V : ℕ → Dir n → ℝ}

theorem bridge (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hd : ∀ j, 0<D j)
    (hp : 0<k) (hM : Tendsto (fun j => M (G j)) atTop (𝓝 (1/(k*FG.J n s 0))))
    (hG : ∀ᶠ j in atTop, Law s (G j)) (hg : ∀ᶠ j in atTop, Law s (g j))
    (hi : Integrable U (σ n)) (hj : ∀ᶠ j in atTop, Integrable (V j) (σ n))
    (ha : Tendsto (fun j => (∫ y in Ioi 0, XU.density (G j) (g j) (D j) y) -
      (∫ y in Ioi 0, proxy n s U (V j) y)) atTop (𝓝 0))
    (hb : Tendsto (fun j => (∫ y in Ioi 0, ZZ.signedLoss (G j) (g j) (D j) y) -
      (∫ y in Ioi 0, drift n s U (V j) y)) atTop (𝓝 0))
    (hc : Tendsto (fun j => ∫ y in Iic 0, XU.density (G j) (g j) (D j) y) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, V j ω ∂σ n) atTop (𝓝 0) ∧
    (Tendsto (fun j => BL.tv (G j) (g j)/D j) atTop (𝓝 (b/(2*k))) ↔
      Tendsto (fun j => YJ.loss n s (σ n) U (V j)) atTop (𝓝 b)) := by
  have hJ := FG.J_pos hs
  letI : NeZero n := ⟨hn.ne'⟩
  have h₁ := (hb.sub hc).div_const (FG.J n s 0)
  rw [sub_zero,zero_div] at h₁
  have hh : Tendsto (fun j => 2*BL.tv (G j) (g j)/(M (G j)*D j) -
      YJ.loss n s (σ n) U (V j)*FG.J n s 0) atTop (𝓝 0) := by
    have ht := ha.add hc
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hj,hG,hg] with j hv hf hg'
    have h := YQ.positive_charge hf hg' (hd j) 0
    simp only [zero_mul,sub_zero,add_zero,one_mul] at h
    unfold proxy
    rw [h,YB.mass_abs hn hs hi hv]
    ring
  constructor
  · refine h₁.congr' ?_
    filter_upwards [hj,hG,hg] with j hv hf hg'
    unfold drift
    rw [YQ.positive_signed hf hg' (hd j),YB.mass_signed_general hn hs hi hv,
      neg_mul,sub_neg_eq_add,add_sub_cancel_left,mul_div_cancel_right₀ _ hJ.ne']
  constructor
  · intro ht
    have hl := ((((ht.const_mul 2).div hM (by positivity)).sub hh).div_const (FG.J n s 0))
    rw [show (2*(b/(2*k))/(1/(k*FG.J n s 0))-0)/FG.J n s 0=b by field_simp;ring] at hl
    refine hl.congr' ?_
    filter_upwards [hG] with j hf
    have hm := hf.M_eq.1
    have hd' := hd j
    field_simp
    ring
  intro ht
  have hl := (hM.mul (hh.add (ht.mul_const (FG.J n s 0)))).div_const 2
  rw [show (1/(k*FG.J n s 0))*(0+b*FG.J n s 0)/2=b/(2*k) by field_simp;ring] at hl
  refine hl.congr' ?_
  filter_upwards [hG] with j hf
  have hm := hf.M_eq.1
  rw [sub_add_cancel]
  have hd' := hd j
  field_simp
  ring

end Planar.YN
