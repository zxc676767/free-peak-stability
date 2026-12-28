import JSLinear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open V.Flat

def J0 (n : ℕ) (s c : ℝ) := moment n (BP.high s c) 0

theorem flat_convex (hs : 0<1+(n:ℝ)*s) (hc : 0<c) (hd : c<d) (hx : 0<x) :
    J0 n s c*(V.flat n s c x-V.ref n s x) ≤
      c/d*J0 n s d*(V.flat n s d x-V.ref n s x)+
      (c/d*J0 n s d+(1-c/d)*J0 n s 0-J0 n s c)*V.ref n s x := by
  have hp := hc.trans hd
  have he (y : ℝ) (hy : 0≤y) : J0 n s y*V.flat n s y x=Real.exp (-x)*(T s x+y)^n :=
    mul_div_cancel₀ _ (mass_pos (high_arc s hy) hs).ne'
  have ht := T_pos s hx
  have hj := (convexOn_pow (𝕜:=ℝ) n).2
    (show T s x+d ∈ Ici (0:ℝ) from (add_pos ht hp).le)
    (show T s x ∈ Ici (0:ℝ) from ht.le)
    (div_pos hc hp).le (sub_nonneg.mpr ((div_le_one hp).mpr hd.le)) (by ring)
  simp only [smul_eq_mul] at hj
  rw [show c/d*(T s x+d)+(1-c/d)*T s x=T s x+c by
    rw [mul_add,div_mul_cancel₀ _ hp.ne'];ring] at hj
  have h₀ := he 0 le_rfl
  rw [← V.ref,add_zero] at h₀
  have h₁ := he c hc.le
  have h₂ := he d hp.le
  linarith only [mul_le_mul_of_nonneg_left hj (Real.exp_pos (-x)).le,h₁,
    congrArg (fun t => c/d*t) h₂,congrArg (fun t => (1-c/d)*t) h₀]

theorem distance_convex (hs : 0<1+(n:ℝ)*s) (hc : 0<c) (hd : c<d) :
    ∃ t∈Icc (0:ℝ) 1, J0 n s c*V.dist n s c ≤ c/d*J0 n s d*V.dist n s d+
      (c/d*J0 n s d+(1-c/d)*J0 n s 0-J0 n s c)*t := by
  have hp := hc.trans hd
  obtain ⟨a,ha,he⟩ := (tv_cross hs hc.le).2
  have hi := (ref_stats hs).1
  have h₀ := (hi.mono_set (Ioc_subset_Ioi_self (b:=a))).integrable
  have hu := ((density_stats hs hc.le).1.mono_set (Ioc_subset_Ioi_self (b:=a))).integrable
  have hv := ((density_stats hs hp.le).1.mono_set (Ioc_subset_Ioi_self (b:=a))).integrable
  refine ⟨∫ x in Ioc (0:ℝ) a,V.ref n s x,⟨?_,?_⟩,?_⟩
  · exact setIntegral_nonneg measurableSet_Ioc fun x hx => (p_pos hs hx.1).le
  · rw [← (ref_stats hs).2.1]
    exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      (p_pos hs hx).le) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rw [← he]
  refine le_trans (b:=c/d*J0 n s d*probe n s d a+_) ?_
    (add_le_add_right (mul_le_mul_of_nonneg_left ((tv_cross hs hp.le).1 a ha.le)
      (mul_nonneg (div_pos hc hp).le (mass_pos (high_arc s hp.le) hs).le)) _)
  have hv' : Integrable (fun y => V.flat n s d y - V.ref n s y) (volume.restrict (Ioc 0 a)) := hv.sub h₀
  unfold probe
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add
    (hv'.const_mul _) (h₀.const_mul _)]
  exact setIntegral_mono_on ((hu.sub h₀).const_mul _)
    ((hv'.const_mul _).add (h₀.const_mul _)) measurableSet_Ioc
      (fun x hx => flat_convex hs hc hd hx.1)

theorem climb {C D J K L A g : ℝ} (hc : 0<c) (hd : c<d) (hk : 0<K)
    (ht : t∈Icc (0:ℝ) 1)
    (h : J*C≤c/d*K*D+(c/d*K+(1-c/d)*L-J)*t)
    (hs : K*A*(g/(d-c))+(K-J)/(d-c)*C+|(K-J)/(d-c)-(K-L)/d| < K*(D/d)) :
    C+A*g<D := by
  have hp := hc.trans hd
  have he := sub_pos.mpr hd
  have hh : ((K-J)/(d-c)-(K-L)/d)*t ≤ |(K-J)/(d-c)-(K-L)/d| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht.2)
  have hw := lt_of_le_of_lt (add_le_add_left hh _) hs
  have hu := sub_pos.mpr hw
  have hv := mul_pos he hu
  have eq : (d-c)*(K*(D/d)-(K*A*(g/(d-c))+(K-J)/(d-c)*C+
      ((K-J)/(d-c)-(K-L)/d)*t)) =
      K*(D-(C+A*g))+(J*C-(c/d*K*D+(c/d*K+(1-c/d)*L-J)*t)) := by
    field_simp
    ring
  rw [eq] at hv
  exact sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le hv
    (add_le_of_nonpos_right (sub_nonpos.mpr h))) hk.le)

end Planar.JS
