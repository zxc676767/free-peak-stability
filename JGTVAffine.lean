import JGTVGauge
import JGTVSplit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem inverse_offset (hc : 0≤c) (hc' : -s*c<1) :
    0 ≤ BP.time (-s) c ∧ T (-s) (BP.time (-s) c) = c := by
  rcases hc.eq_or_lt with rfl|h
  · simp [BP.time,T_zero]
  have ht : c ∈ BP.interval (-s) := ⟨h,hc'⟩
  exact ⟨(MT.time_pos ht).le,T_time ht⟩

theorem reflect (s d : ℝ) : T s (-d) = -T (-s) d := by
  by_cases hs : s=0
  · simp [T,hs]
  simp only [T,if_neg hs,if_neg (neg_ne_zero.mpr hs),neg_neg,mul_neg,neg_mul,div_neg]

/-- The first term is solely the mass bound above the original peak. -/
def overflow (f : Space n → ℝ) (s k c : ℝ) (W : Set (Space n)) :=
  M f*(k*c)^n*volume.real W*(Real.exp (BP.time (-s) c)-1)

def levelError (f : Space n → ℝ) (s k c : ℝ) (W : Set (Space n)) (z : Space n) (y : ℝ) :=
  delta (level f y) (shell W z (k*(T s y+c))) * (M f*Real.exp (-y))

/-- A real gauge distance estimate from an arbitrary family of affine
comparison levels. Normalization is absorbed by comparing masses. -/
theorem affine_cost (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hc : 0≤c) (hc' : -s*c<1)
    (hW : PR.Solid W) (h₀ : 0 ∈ W) (z : Space n) :
    IntegrableOn (levelError f s k c W z) (Ioi 0) ∧
    FP.dist s f ≤ overflow f s k c W + ∫ y in Ioi 0, levelError f s k c W z y := by
  let d := BP.time (-s) c
  obtain ⟨hd,ht⟩ := inverse_offset hc hc'
  obtain ⟨g,r,hg,he,hr,hpos,hneg⟩ := comparison hf hn hs hk hW h₀ z d
  obtain ⟨hi,hb⟩ := scaled_tv hf.M_eq.1 hr hf hg
  have hslice (y : ℝ) (hy : -d < y) :
      HI.slice g (M f/r) y = shell W z (k*(T s y+c)) := by
    simpa only [d,ht] using hpos y hy
  have hmain : EqOn (scaled (M f) r f g) (levelError f s k c W z) (Ioi 0) := by
    intro y hy
    rw [scaled_slice hf.M_eq.1 hr hf hg,hslice y ((neg_nonpos.mpr hd).trans_lt hy)]
    rfl
  refine ⟨hi.integrableOn.congr_fun hmain measurableSet_Ioi,
    (FP.upper hg he).trans (hb.trans ?_)⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hmain]
  refine split_height hd hi ?_ ?_
  · intro y hy
    rw [scaled_slice hf.M_eq.1 hr hf hg,no_above hf (hy.trans_le (neg_nonpos.mpr hd)),hneg y hy]
    simp [delta_empty]
  intro y hy
  have hp := hf.M_eq.1
  have hu : 0 < T s y+c := by
    have h := T_strict s hy.1
    rw [reflect,ht] at h
    linarith only [h]
  have hv : T s y+c ≤ c := by
    have h := T_strict s hy.2
    rw [T_zero] at h
    exact add_le_of_nonpos_left h.le
  rw [scaled_slice hp hr hf hg,no_above hf hy.2,hslice y hy.1,delta_symm,delta_empty,
    shell_vol _ _ (mul_pos hk hu).le]
  have h₁ := pow_le_pow_left₀ (mul_pos hk hu).le (mul_le_mul_of_nonneg_left hv hk.le) n
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hW.pos.le)
    (mul_pos hp (Real.exp_pos (-y))).le
  exact h₂.trans_eq (by ring)

end Planar.JGTV
