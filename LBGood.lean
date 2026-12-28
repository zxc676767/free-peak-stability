import LBPair
import HISlice

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

def shift (f g : E → ℝ) := Real.log (M g)-Real.log (M f)
def Vmin (u s : ℝ) := V₀ u*(T s 1)^2
def sep (s : ℝ) := T s 3 - T s 2
def budget (s u C : ℝ) := T s 4 + 2*C/((1/mass s u 1)*Real.exp (-4))

theorem Vmin_pos (hu : 0<u) (s : ℝ) : 0<Vmin u s :=
  mul_pos (vol_pos hu) (pow_pos (T_pos _ one_pos) _)

theorem sep_pos (s : ℝ) : 0<sep s :=
  sub_pos.mpr (T_strict s (by norm_num))

theorem budget_pos (hs : 0<1+2*s) (hu : 0<u) (hC : 0<C) : 0<budget s u C :=
  add_pos (T_pos _ (by norm_num)) (div_pos (by positivity)
    (mul_pos (one_div_pos.mpr (mass_pos hs hu zero_le_one)) (Real.exp_pos _)))

theorem slice_diff (hu : 0<u) (hc : 0≤c) (ht : 0<t) (hh : t≤U) :
    delta (slice u 0 t) (slice u c t) ≤ U*c := by
  have hi : slice u 0 t ⊆ slice u c t := by
    rintro q ⟨h₁,h₂⟩
    exact ⟨h₁,h₂.1,h₂.2.trans (by linarith)⟩
  have hw := measureReal_mono (μ:=volume) hi (compact ..).measure_lt_top.ne
  apply (KT.nested (compact ..) (compact ..) (Or.inl hi)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hw),neg_sub,body_vol hu ht,slice_volume hu hc ht.le]
  linarith only [mul_le_mul_of_nonneg_right hh hc]

theorem good (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) (hc' : c≤1)
    (hg : Law s g) (he : tv (lawFn s u c) g ≤ C*c) (ht : 1≤t) (ht' : t≤3) :
    ∃ y∈Ioo t (t+1), M (lawFn s u c)*Real.exp (-y) ≠ M g ∧
      delta (slice u 0 (T s y)) (HI.slice g (M (lawFn s u c)) y) ≤ budget s u C*c := by
  obtain ⟨hf,hM,hl⟩ := normalized hs hu hc
  have hm : 1/mass s u 1 ≤ M (lawFn s u c) := by
    rw [hM]
    exact one_div_le_one_div_of_le (mass_pos hs hu hc)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (J1pos hs).le))

  obtain ⟨y,hy,hr,h⟩ := HI.good hf.M_eq.1 hf hg t
  have hy' := zero_lt_one.trans (ht.trans_lt hy.1)
  have hl' : HI.slice (lawFn s u c) (M (lawFn s u c)) y = slice u c (T s y) := hl _ hy'
  rw [hl'] at h
  have hm' := mul_le_mul hm
    (Real.exp_le_exp.mpr (show (-4:ℝ) ≤ -(t+1) by linarith)) (Real.exp_pos _).le hf.M_eq.1.le
  have hb := (mul_le_mul_of_nonneg_left hm' (delta_nn (slice u c (T s y))
    (HI.slice g (M (lawFn s u c)) y))).trans (h.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hp := mul_pos (one_div_pos.mpr (mass_pos hs hu zero_le_one)) (Real.exp_pos (-4))
  refine ⟨y,hy,hr,(delta_triangle (compact ..) (compact u c (T s y))
    (show IsCompact (HI.slice g (M (lawFn s u c)) y) from
      hg.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _)))).trans ?_⟩
  rw [budget,add_mul,div_mul_eq_mul_div,mul_assoc (2:ℝ)]
  exact add_le_add (slice_diff hu hc (T_pos s hy')
    ((T_strict s).monotone (by linarith only [hy.2,ht']))) ((le_div_iff₀ hp).mpr hb)

structure Two (s u d p D : ℝ) (K : Set E) (z : E) (A B : ℝ) : Prop where
  lo : T s 1 ≤ A
  hi : B ≤ T s 4
  apart : sep s ≤ B-A
  pos : 0<p*(d+A)
  first : delta (slice u 0 A) (shell K z (p*(d+A))) ≤ D
  second : delta (slice u 0 B) (shell K z (p*(d+B))) ≤ D

end Planar.LB
