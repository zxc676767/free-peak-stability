import MVFirst
import MVSupport

/-! Supporting hyperplanes in moment coordinates and the dual integral
identity. A constant term disappears by testing zero and twice the
original profile. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.MT.Var
variable {I : Set ℝ} {R S w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}

def unitVec (i : Fin (k+1)) : Coord k := fun j => if i = j then 1 else 0

theorem sum_unit (v : Coord k) : (∑ i, v i • unitVec i) = v := by
  ext j
  simp [Finset.sum_apply,unitVec]

theorem functional (g : Coord k →L[ℝ] ℝ) (v : Coord k) :
    g v = ∑ i, g (unitVec i) * v i := by
  conv_lhs => rw [← sum_unit v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem dual_value (h : System I n w η k) (hr : Adm I R) (hs : Adm I S)
    (g : Coord k →L[ℝ] ℝ) :
    g (first I n w η k R S) =
      (n:ℝ) * ∫ t in I, (combo η (fun i => g (unitVec i)) t * R t ^ (n-1) * w t) * S t := by
  let p := fun (i : Fin (k+1)) t => g (unitVec i) * ((η i.val t * w t * S t) * R t ^ (n-1))
  have hp (i : Fin (k+1)) (_ : i ∈ Finset.univ) : IntegrableOn (p i) I :=
    (first_int h hr hs i).integrable.const_mul _
  rw [functional]
  trans (n:ℝ) * ∑ i, ∫ t in I, p i t
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [first,delta,show (∫ t in I, p i t) = _ from integral_const_mul (g (unitVec i))
      (fun t => (η i.val t * w t * S t) * R t ^ (n-1)),mul_left_comm]
  rw [← integral_finset_sum _ hp]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [p,combo,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem dual (h : System I n w η k) (hr : Adm I R) (hc : 0 ∉ interior (C I n w η k R)) :
    ∃ c : Fin (k+1) → ℝ, c ≠ 0 ∧
      (∀ S, Adm I S → 0 ≤ ∫ t in I, (combo η c t * R t ^ (n-1) * w t) * S t) ∧
      (∫ t in I, (combo η c t * R t ^ (n-1) * w t) * R t) = 0 := by
  obtain ⟨g,hg,hg'⟩ := support (convex_C h hr) (zero_C hr) hc
  let c := fun i : Fin (k+1) => g (unitVec i)
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.dim
  have hp (S) (hs : Adm I S) : g (first I n w η k R R) ≤ g (first I n w η k R S) := by
    have he := hg' _ ⟨S,hs,rfl⟩
    rwa [map_sub,sub_nonneg] at he
  have hz : g (first I n w η k R R) = 0 := by
    apply le_antisymm
    · have h0 : first I n w η k R (fun _ => 0) = 0 := by ext i; simp [first,delta]
      simpa only [h0,map_zero] using hp _ (adm_zero h.dom)
    have hh := hp _ (adm_add hr hr)
    rw [first_add h hr hr hr,map_add] at hh
    linarith
  refine ⟨c,?_,?_,?_⟩
  · intro he
    apply hg
    apply ContinuousLinearMap.ext
    intro v
    rw [functional]
    change ∑ i, c i * v i = 0
    simp [he]
  · intro S hs
    apply nonneg_of_mul_nonneg_right _ hn
    rw [← dual_value h hr hs g,← hz]
    exact hp S hs
  rw [dual_value h hr hr g] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn.ne'

end Planar.MT.Var
