import FOCap
import VFDensity

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

variable {K : Set (Space 1)}

theorem exp_int :
    IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-y)) = 1 := by
  have h : (∫ y in Ioi (0:ℝ), Real.exp (-y)) = 1 := by rw [integral_exp_neg_Ioi]; simp
  exact ⟨by by_contra hi; rw [integral_undef hi] at h;exact zero_ne_one h,h⟩

theorem t_int :
    IntegrableOn (fun y : ℝ => Real.exp (-y)*y) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*y) = 1 := by
  have h : (∫ y in Ioi (0:ℝ), Real.exp (-y)*y) = 1 := by
    simpa [moment,T] using (linear_moment 1)
  exact ⟨by by_contra hi; rw [integral_undef hi] at h;exact zero_ne_one h,h⟩

theorem line_mass (a b : ℝ) : BP.moment 1 (fun t => a+b*t) 0 = a+b := by
  have e : (fun t : ℝ => Real.exp (-t)*(a+b*t)^1*t^0) =
      fun t => Real.exp (-t)*a+(Real.exp (-t)*t)*b := by funext t;ring
  rw [BP.moment,e,integral_add (exp_int.1.integrable.mul_const _) (t_int.1.integrable.mul_const _),
    integral_mul_const,integral_mul_const,exp_int.2,t_int.2,one_mul,one_mul]

theorem line_int (a b : ℝ) : IntegrableOn
    (fun t : ℝ => Real.exp (-t)*(a+b*t)) (Ioi 0) := by
  have e : (fun t : ℝ => Real.exp (-t)*(a+b*t)) =
      fun t => Real.exp (-t)*a+(Real.exp (-t)*t)*b := by funext t;ring
  rw [e]
  exact (exp_int.1.integrable.mul_const _).add (t_int.1.integrable.mul_const _)

theorem cap_law (hm : 0 < m) (hc : 0 ≤ c) (hk : PR.Solid K) (h₀ : 0 ∈ K)
    (hv : m*volume.real K*(1+c)=1) (z : Space 1) :
    Law 0 (cap m c K z) ∧ M (cap m c K z) = m ∧
    ProfileOf (cap m c K z) (BP.high 0 c) ∧
    ∀ t > 0, level (cap m c K z) t = shell K z (t+c) := by
  have hu := cap_usc hm hk h₀ z c
  have hn (x : Space 1) : 0 ≤ cap m c K z x :=
    le_min hm.le (gauge_bounds (mul_pos hm (Real.exp_pos c)) _ _ _).1
  have h₁ (x : Space 1) : cap m c K z x ≤ m := min_le_left _ _
  have hK (t : ℝ) (ht : 0 < t) : IsCompact {x | m*Real.exp (-t) ≤ cap m c K z x} := by
    rw [cap_level hm hc hk h₀ ht]
    exact shell_compact hk z _
  have hs (t : ℝ) (ht : 0 < t) :
      m*volume.real {x | m*Real.exp (-t) ≤ cap m c K z x} =
      (m*volume.real K*c + m*volume.real K*t)^1 := by
    rw [cap_level hm hc hk h₀ ht,shell_vol K z (add_nonneg ht.le hc)]
    ring
  have hM : BP.moment 1 (fun t => m*volume.real K*c + m*volume.real K*t) 0 = 1 := by
    rw [line_mass];linarith only [hv]
  obtain ⟨hi,hg⟩ := PR.layer_mass hm hu.measurable hn h₁ hK
    (show ∀ t > (0:ℝ), m*volume.real {x | m*Real.exp (-t) ≤ cap m c K z x} =
      (m*volume.real K*c + m*volume.real K*t)^1 from hs) hM
  have h := cap_peak hm hc hk h₀ z
  refine ⟨⟨hn,hi,hg,hu,fun h => (lt_irrefl _ h).elim,fun _ => cap_shape hm hk h₀ z c,
    fun h => (lt_irrefl _ h).elim⟩,h,?_,fun t ht => by
      rw [level,h];exact cap_level hm hc hk h₀ ht⟩
  have he : BP.high 0 c = (fun t => c+1*t) := by ext;simp [BP.high,T,add_comm]
  intro t ht
  rw [he,line_mass,level,h,hs t ht]
  apply (eq_div_iff (by positivity : c+1 ≠ 0)).mpr
  linear_combination (c+t)*hv

end Planar.FO
