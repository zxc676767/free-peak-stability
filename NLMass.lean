import NLFlow

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

def root (K : ℝ → Set (Space n)) (t : ℝ) := (volume.real (K t))^(1/(n:ℝ))

def mass (s : ℝ) (K : ℝ → Set (Space n)) :=
  ∫ y in Ioi (0:ℝ), Real.exp (-y) * volume.real (K (T s y))

theorem flow_root (hn : 0<n) (h : Flow K) (s : ℝ) : CX.Arc s (fun y => root K (T s y)) := by
  refine PR.arc_of_concavity (R:=root K) (fun _ ht =>
    Real.rpow_pos_of_pos (h.solid ht.1).pos _) ?_ ⟨PR.domain_convex s,?_⟩
  · intro x _ y _ hxy
    exact Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (h.mono hxy) (h.compact _).measure_lt_top.ne) (by positivity)
  intro x hx y hy a b ha hb he
  exact ND.bm hn (h.compact _) (h.compact _) (h.compact _)
    (h.convex _) (h.convex _) (h.convex _) (h.solid hx.1).pos (h.solid hy.1).pos
    ha hb he (fun _ hp _ hq => h.mix hp hq ha hb he)

theorem flow_mass (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K) : 0 < mass s K := by
  have he := BP.mass_pos (flow_root hn h s) hs
  simpa only [mass,BP.moment,root,pow_zero,mul_one,CX.rroot measureReal_nonneg hn] using he

theorem flow_moment (K : ℝ → Set (Space n)) (s : ℝ) (hn : 0<n)
    (hm : 0<m) : BP.moment n (fun y =>
      (m * volume.real (K (T s y)))^(1/(n:ℝ))) 0 = m * mass s K := by
  simp only [BP.moment,pow_zero,mul_one,CX.rroot (mul_nonneg hm.le measureReal_nonneg) hn]
  rw [mass,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

end Planar.NL
