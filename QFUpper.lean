import QFWidth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


theorem dropMean_small (hn : 0 < n) (h : (n:ℝ) ≤ a) : dropMean n a ≤ Real.sqrt (n:ℝ) := by
  have ha : 0 < a := (show 0 < (n:ℝ) by positivity).trans_le h
  have hd := dropMean_pos hn ha
  have h1 : dropMean n a ≤ width n a := by rw [width_eq];linarith
  have h2 := (mul_le_mul_of_nonneg_right h1 hd.le).trans (width_bound hn ha)
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),Real.sqrt_nonneg (n:ℝ)]

theorem width_small (hn : 0 < n) (ha : 0 < a) (hM : 0 ≤ M)
    (hb : a ≤ n + M*Real.sqrt (n:ℝ)) :
    width n a ≤ (M+1)*Real.sqrt (n:ℝ) := by
  rcases le_total (n:ℝ) a with h|h
  · rw [width_eq]
    linarith only [dropMean_small hn h,hb]
  have h1 : width n a ≤ dropMean n a := by rw [width_eq];linarith
  have h2 := (mul_le_mul_of_nonneg_left h1 (width_nonneg hn ha)).trans (width_bound hn ha)
  have e : width n a ≤ Real.sqrt (n:ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),Real.sqrt_nonneg (n:ℝ)]
  linarith only [e,mul_nonneg hM (Real.sqrt_nonneg (n:ℝ))]

theorem upper_variance (hn : 0 < n) (hM : 1 ≤ M) (hβ : 27 ≤ (1-β)*M^2) :
    β*n ≤ BP.var n (BP.low 0 (n + M*Real.sqrt (n:ℝ))) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt (n:ℝ) :=
    by simpa using Real.sqrt_le_sqrt hn'
  let x := M*Real.sqrt (n:ℝ)
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hM hs
  let a := n+x
  have ha : (n:ℝ) ≤ a := by unfold a;linarith
  have hp : 0 < a := by linarith
  have hd := dropMean_pos hn hp
  have hw : 1+width n a ≤ 3*x := by
    have e : a - n = x := by unfold a;ring
    rw [width_eq,e]
    have hM' : Real.sqrt (n:ℝ) ≤ x := le_mul_of_one_le_left (Real.sqrt_nonneg _) hM
    linarith only [hM',hx,dropMean_small hn ha]
  have h4 := fourth_bound hn ha
  rw [show a-(n:ℝ) = x by unfold a;ring] at h4
  have e : (1+width n a)*dropMean n a*x^2 ≤ 27*(n:ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hd.le) (sq_nonneg x)
    nlinarith only [h1,h4,show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith only [hn']]
  have e' : (1+width n a)*dropMean n a*x^2 ≤ (1-β)*n*x^2 := by
    apply e.trans
    rw [show x^2 = M^2*n by unfold x;rw [mul_pow,Real.sq_sqrt (by positivity)]]
    linarith only [mul_le_mul_of_nonneg_right hβ (sq_nonneg (n:ℝ))]
  change β*n ≤ BP.var n (BP.low 0 a)
  rw [variance_eq hn hp]
  linarith only [le_of_mul_le_mul_right e' (sq_pos_of_pos (show 0 < x by linarith))]

end Planar.QF
