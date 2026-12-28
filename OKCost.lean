import OKBalance

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}
open HI JGTV
variable {n : ℕ} {f : Space n → ℝ} {W : Set (Space n)}

def balError (q : ℝ → ℝ) (f : Space n → ℝ) (s k c : ℝ) (W : Set (Space n)) (z : Space n) (y : ℝ) :=
  bal (q y) (level f y) (shell W z (k*(T s y+c))) * (M f*Real.exp (-y))

/-- A real gauge distance estimate from an arbitrary family of affine
comparison levels. Normalization is absorbed by comparing masses. -/
theorem balanced_cost (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hc : 0≤c) (hc' : -s*c<1)
    (hW : PR.Solid W) (h₀ : 0 ∈ W) (z : Space n) {q : ℝ → ℝ}
    (hq : IntegrableOn (fun y => q y * (M f*Real.exp (-y))) (Ioi 0))
    (heq : (∫ y in Ioi 0, q y * (M f*Real.exp (-y))) = 0) :
    IntegrableOn (balError q f s k c W z) (Ioi 0) ∧
    FP.dist s f ≤ overflow f s k c W + ∫ y in Ioi 0, balError q f s k c W z y := by
  let d := BP.time (-s) c
  obtain ⟨hd,ht⟩ := inverse_offset hc hc'
  obtain ⟨g,r,hg,he,hr,hpos,hneg⟩ := comparison hf hn hs hk hW h₀ z d
  let p := (Ioi (0:ℝ)).indicator q
  have he' : (fun y => p y * (M f*Real.exp (-y))) =
      (Ioi (0:ℝ)).indicator (fun y => q y * (M f*Real.exp (-y))) := by
    ext y
    simp [p,indicator]
  obtain ⟨hi,hb⟩ := balanced_tv (q:=p) hf.M_eq.1 hr hf hg
    (by rw [he']; exact hq.integrable_indicator measurableSet_Ioi)
    (by rw [he',integral_indicator measurableSet_Ioi];exact heq)
  have hslice (y : ℝ) (hy : -d < y) :
      HI.slice g (M f/r) y = shell W z (k*(T s y+c)) := by
    simpa only [d,ht] using hpos y hy
  have hmain : EqOn (pooled p (M f) r f g) (balError q f s k c W z) (Ioi 0) := by
    intro y hy
    rw [pooled,show p y = q y from indicator_of_mem hy _,hslice y ((neg_nonpos.mpr hd).trans_lt hy)]
    rfl
  refine ⟨hi.integrableOn.congr_fun hmain measurableSet_Ioi,
    (FP.upper hg he).trans (hb.trans ?_)⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hmain]
  refine split_height hd hi ?_ ?_
  · intro y hy
    rw [pooled,show p y = 0 from indicator_of_not_mem (not_lt.mpr (hy.le.trans (neg_nonpos.mpr hd))) _,no_above hf (hy.trans_le (neg_nonpos.mpr hd)),hneg y hy]
    simp [bal_empty]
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
  rw [pooled,show p y = 0 from indicator_of_not_mem (not_lt.mpr hy.2.le) _,no_above hf hy.2,hslice y hy.1,bal_empty,
    shell_vol _ _ (mul_pos hk hu).le]
  have h₁ := pow_le_pow_left₀ (mul_pos hk hu).le (mul_le_mul_of_nonneg_left hv hk.le) n
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hW.pos.le)
    (mul_pos hp (Real.exp_pos (-y))).le
  exact h₂.trans_eq (by ring)



end Planar.OK
