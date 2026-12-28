import JGTVNested

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

def floorV (n : ℕ) (s : ℝ) := ((JS.target n s/2)*T s 1)^n

theorem floorV_pos (hs : 0<1+(n:ℝ)*s) : 0<floorV n s :=
  pow_pos (mul_pos (half_pos (JS.target_pos hs)) (T_pos _ one_pos)) _

theorem secant_floor (hs : 0<1+(n:ℝ)*s) (hk : JS.target n s/2 ≤ JS.slopeF s u v f)
    (hc : 0 ≤ JS.offsetF s u v f) (hy : 1≤y) :
    floorV n s ≤ JS.secant s u v f y ^ n := by
  have hl := half_pos (JS.target_pos hs)
  have ht := T_pos s one_pos
  unfold floorV JS.secant JS.model BP.high
  exact pow_le_pow_left₀ (mul_pos hl ht).le (mul_le_mul hk
    (((T_strict s).monotone hy).trans (le_add_of_nonneg_right hc)) ht.le (hl.le.trans hk)) n

theorem probe (hf : Law s f) (hg : Law s g) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hW : PR.Solid W) (h₀ : 0 ∈ W) (he : g=TD.gauge s (M g) W z)
    (hk : JS.target n s/2 ≤ JS.slopeF s u v f) (hc : 0 ≤ JS.offsetF s u v f)
    (ha : 1≤a) (ha' : a≤3) :
    ∃ y ∈ Ioo a (a+1), ∃ A, SameRay W A ∧
      delta (H s u v f z y) A ≤ (2*tv f g)/(floorV n s*Real.exp (-4)) := by
  obtain ⟨y,hy,hne,hgap⟩ := HI.good hf.M_eq.1 hf hg a
  have hy' := ha.trans hy.1.le
  have hy'' := zero_lt_one.trans_le hy'
  have hkp := scale_pos hf ((half_pos (JS.target_pos hs)).trans_le hk)
  have hr := mul_pos hkp (add_pos_of_pos_of_nonneg (T_pos s hy'') hc)
  obtain ⟨A,hA,hS⟩ := aligned hf hg hW h₀ he hne hr
  refine ⟨y,hy,A,hA,?_⟩
  have he' : HI.slice f (M f) y =
      shell (H s u v f z y) z (scale s u v f*(T s y+JS.offsetF s u v f)) := by
    rw [H,shell_body f hkp hc z (MT.T_mem s hy''),BP.K_T]
    rfl
  rw [he',hS,delta_shell _ _ _ hr] at hgap
  have hl : JS.secant s u v f y ^ n =
      M f*(scale s u v f*(T s y+JS.offsetF s u v f))^n := by
    rw [JS.secant,JS.model,BP.high,mul_pow,mul_pow,← scale_pow hf hn u v,mul_assoc]
  have hp := floorV_pos hs
  rw [le_div_iff₀ (mul_pos hp (Real.exp_pos _))]
  have hh := mul_le_mul (secant_floor hs hk hc hy') (Real.exp_le_exp.mpr
    (show (-4:ℝ)≤ -(a+1) by linarith only [ha'])) (Real.exp_pos _).le
    (hp.le.trans (secant_floor hs hk hc hy'))
  rw [hl] at hh
  apply (mul_le_mul_of_nonneg_left hh (delta_nn _ _)).trans
  linarith only [hgap]

theorem probe_vol (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : JS.target n s/2 ≤ JS.slopeF s u v f) (hc : 0 ≤ JS.offsetF s u v f)
    (hy : 1≤y) (z : Space n)
    (h : |JS.secant s u v f y ^ n-JS.profile s f y ^ n| ≤ r) :
    |1-volume.real (H s u v f z y)| ≤ r/floorV n s := by
  have hl := secant_floor hs hk hc hy
  have hp := floorV_pos hs
  have he := H_volume hf hn ((half_pos (JS.target_pos hs)).trans_le hk)
    hc z (zero_lt_one.trans_le hy)
  rw [← he] at h
  rw [le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (by
    rw [← abs_of_pos (hp.trans_le hl),← abs_mul,mul_sub,mul_one]
    exact h)

end Planar.JGTV
