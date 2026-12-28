import Cubic
import Mathlib.Analysis.Convex.Function

/-! The explicit Mellin counterexample from Remark 8.3, extended by
zero to negative inputs. The endpoint t = 1 belongs to its positive set. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MellinCap

def phi : ℝ → ℝ := (Icc (0:ℝ) 1).indicator (fun t => (3/2-t)^3)

theorem phi_on {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : phi t = (3/2-t)^3 :=
  indicator_of_mem ht _

theorem phi_zero : phi 0 = 27/8 := by rw [phi_on (left_mem_Icc.mpr zero_le_one)]; norm_num

theorem phi_one : phi 1 = 1/8 := by rw [phi_on (right_mem_Icc.mpr zero_le_one)]; norm_num

theorem phi_off {t : ℝ} (ht : 1 < t) : phi t = 0 :=
  indicator_of_not_mem (fun h => ht.not_le h.2) _

theorem phi_integrable : Integrable phi := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact (show Continuous (fun t : ℝ => (3/2-t)^3) by fun_prop).integrableOn_Icc

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by
  by_cases h : t ∈ Icc (0:ℝ) 1
  · rw [phi_on h]
    exact pow_nonneg (by linarith only [h.2]) _
  · rw [phi,indicator_of_not_mem h]

theorem phi_positive : {t | 0 < phi t} = Icc (0:ℝ) 1 := by
  ext t
  constructor
  · intro h
    by_contra ht
    exact (show 0 < phi t from h).ne' (indicator_of_not_mem ht _)
  · intro h
    change 0 < phi t
    rw [phi_on h]
    exact pow_pos (by linarith only [h.2]) _

theorem phi_deriv : HasDerivWithinAt phi (-(27/4)) (Ici 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => (3/2-t)^3) (-(27/4)) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).const_sub (3/2:ℝ)).pow 3) using 1
    norm_num
  refine h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with t ht hl
  exact phi_on ⟨ht,le_of_lt hl⟩

theorem phi_affine (t : ℝ) (ht : 0 < phi t) : phi t ^ (1/3:ℝ) = 3/2-t := by
  have h : t ∈ Icc (0:ℝ) 1 := phi_positive ▸ (show t ∈ {t | 0 < phi t} from ht)
  rw [phi_on h,show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by linarith only [h.2]) (by norm_num)]

theorem phi_concave : ConcaveOn ℝ {t | 0 < phi t} (fun t => phi t ^ (1/3:ℝ)) := by
  have hconv : Convex ℝ {t | 0 < phi t} := by rw [phi_positive]; exact convex_Icc _ _
  refine ⟨hconv,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [phi_affine x hx,phi_affine y hy,phi_affine _ (hconv hx hy ha hb hab)]
  simp only [smul_eq_mul]
  linarith only [hab]

end Planar.MellinCap
