import BAHBound
import JGTVSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

def envelope (n : ℕ) (s C y : ℝ) := Real.exp (-y)*(C*(1+T s y)^n)

def term (s : ℝ) (F G : ℕ → Space n → ℝ) (j : ℕ) (y : ℝ) :=
  HI.gap (M (F j)) (F j) (G j) y / rate s F j

def residue (s u v : ℝ) (F : ℕ → Space n → ℝ) (j : ℕ) (y : ℝ) :=
  Real.exp (-y) * |M (F j)*volume.real (level (F j) y) -
    M (F j)*JGTV.scale s u v (F j)^n * (T s y+offsetF s u v (F j))^n| / rate s F j

theorem envelope_int (hs : 0<1+(n:ℝ)*s) (C : ℝ) :
    IntegrableOn (envelope n s C) (Ioi 0) := by
  refine ((JGTV.weight_int hs (show (0:ℝ)≤1 from zero_le_one)).const_mul C).congr ?_
  filter_upwards with y
  simp only [envelope,JGTV.weight,BP.high,add_comm (T s y)]
  ring

theorem residue_eq (hn : 0<n) (hf : Law s (F j)) (u v : ℝ) :
    residue s u v F j =
      fun y => |JS.diff n (profile s (F j)) (secant s u v (F j)) y| / rate s F j := by
  funext y
  rw [residue,JS.diff,abs_mul,abs_of_pos (Real.exp_pos _),profile_pow hf hn,
    JGTV.scale_pow hf hn,secant,model,BP.high,mul_pow,abs_sub_comm]

theorem residue_nn (s u v : ℝ) (F : ℕ → Space n → ℝ) (j : ℕ) (y : ℝ) :
    0≤residue s u v F j y :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.sqrt_nonneg _)

/-- The entire scalar profile error vanishes at the square-root scale,
even after multiplication by the second moment weight. -/
theorem residue_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) :
    ∃ A>0, ∀ᶠ j in atTop,
      IntegrableOn (residue s u v F j) (Ioi 0) ∧
      IntegrableOn (fun y => residue s u v F j y*(1+y^2)) (Ioi 0) ∧
      (∫ y in Ioi 0, residue s u v F j y*(1+y^2)) ≤ A*rate s F j := by
  obtain ⟨A,hA,hb⟩ := JS.near_bound hn hs h
  refine ⟨A,hA,?_⟩
  filter_upwards [hf.eventually hb,hf.eventually (near_data n s),rate_pos hf,
    hf.eventually (near_cross hn hs h)] with j hj hd he hc
  have hx := hc.2.2
  have hi := (diff_zero hs hx.first hx.second).1.abs
  have hk := weight_int hs hx.first hx.second
  rw [residue_eq hn hd.1]
  refine ⟨hi.div_const _,?_,?_⟩
  · simp only [div_mul_eq_mul_div]
    exact hk.div_const _
  simp only [div_mul_eq_mul_div]
  rw [integral_div,div_le_iff₀ he,mul_assoc,←sq,rate,Real.sq_sqrt hd.2.le]
  exact hj.2.1

theorem residue_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) :
    (∀ᶠ j in atTop, IntegrableOn (residue s u v F j) (Ioi 0)) ∧
    Tendsto (fun j => ∫ y in Ioi 0, residue s u v F j y) atTop (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := residue_bound hn hs h hf
  have h₀ := (rate_limit hf).const_mul A
  rw [mul_zero] at h₀
  refine ⟨hb.mono fun _ hj => hj.1,squeeze_zero'
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => residue_nn ..)) ?_ h₀⟩
  filter_upwards [hb] with j hj
  exact le_trans (integral_mono hj.1 hj.2.1 fun y =>
    le_mul_of_one_le_right (residue_nn ..) (le_add_of_nonneg_right (sq_nonneg y))) hj.2.2

end Planar.BAH