import FSOCost
import FOCapLaw

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}

variable {K : Set (Space 1)}

theorem t_int (hs : 0 < 1+s) :
    IntegrableOn (fun y : ℝ => Real.exp (-y)*T s y) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*T s y) = 1/(1+s) := by
  have hs' : 0 < 1+((1:ℕ):ℝ)*s := by simpa
  refine ⟨by simpa using ref_int hs' (by decide : 0 ≤ 2),?_⟩
  rw [eq_div_iff hs.ne',mul_comm]
  simpa [moment,normC] using ref_mass hs'

theorem line_mass (hs : 0 < 1+s) (a b : ℝ) :
    BP.moment 1 (fun t => a+b*T s t) 0 = a+b/(1+s) := by
  have e : (fun t : ℝ => Real.exp (-t)*(a+b*T s t)^1*t^0) =
      fun t => Real.exp (-t)*a+(Real.exp (-t)*T s t)*b := by funext t;ring
  rw [BP.moment,e,integral_add (exp_int.1.integrable.mul_const _)
    ((t_int hs).1.integrable.mul_const _),integral_mul_const,integral_mul_const,
    exp_int.2,(t_int hs).2]
  ring

theorem line_int (hs : 0 < 1+s) (a b : ℝ) : IntegrableOn
    (fun t : ℝ => Real.exp (-t)*(a+b*T s t)) (Ioi 0) := by
  have e : (fun t : ℝ => Real.exp (-t)*(a+b*T s t)) =
      fun t => Real.exp (-t)*a+(Real.exp (-t)*T s t)*b := by funext t;ring
  rw [e]
  exact (exp_int.1.integrable.mul_const _).add ((t_int hs).1.integrable.mul_const _)

theorem cap_law (hs : 0 < 1+s) (hm : 0 < m) (hc : 0 ≤ c)
    (hk : PR.Solid K) (h₀ : 0 ∈ K)
    (hv : m*volume.real K*(c+1/(1+s))=1) (z : Space 1) :
    Law s (cap s c m K z) ∧ M (cap s c m K z) = m ∧
    ProfileOf (cap s c m K z) (BP.high s c) ∧
    ∀ t > 0, level (cap s c m K z) t = shell K z (T s t+c) := by
  have hu := usc_gauge (s:=s) hm hc hk h₀ z
  have hlev (t : ℝ) (ht : 0 < t) :
      {x | m*Real.exp (-t) ≤ cap s c m K z x} = shell K z (T s t+c) :=
    Set.ext (fun _ => level_cap hm hc hk h₀ ht)
  have hK (t : ℝ) (ht : 0 < t) : IsCompact {x | m*Real.exp (-t) ≤ cap s c m K z x} := by
    rw [hlev t ht]
    exact shell_compact hk z _
  have hi (t : ℝ) (ht : 0 < t) :
      m*volume.real {x | m*Real.exp (-t) ≤ cap s c m K z x} =
      (m*volume.real K*c + m*volume.real K*T s t)^1 := by
    rw [hlev t ht,shell_vol K z (add_nonneg (T_pos s ht).le hc)]
    ring
  have hM : BP.moment 1 (fun t => m*volume.real K*c + m*volume.real K*T s t) 0 = 1 := by
    rw [line_mass hs];linear_combination hv
  obtain ⟨hj,hg⟩ := PR.layer_mass hm hu.measurable
    (fun x => (bounds hm s c K z x).1) (fun x => (bounds hm s c K z x).2) hK hi hM
  have h := peak_cap hm s hc hk h₀ z
  refine ⟨⟨fun x => (bounds hm s c K z x).1,hj,hg,hu,
    PR.shape_of_cost (cost hm hc hk h₀)⟩,h,?_,fun t ht => by
      rw [level,h];exact hlev t ht⟩
  have he : BP.high s c = (fun t => c+1*T s t) := by ext;simp [BP.high,add_comm]
  intro t ht
  rw [he,line_mass hs,level,h,hi t ht]
  apply (eq_div_iff (by positivity : c+1/(1+s) ≠ 0)).mpr
  linear_combination (c+T s t)*hv

end Planar.FSO
