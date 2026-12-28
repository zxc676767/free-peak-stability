import MTBase

/-! An integrable kernel supported on finitely many atoms and the positive spline coefficients. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {ν : Measure ℝ}

theorem atom_integral (hi : Integrable f ν) (A : Finset ℝ)
    (ha : ∀ᵐ a ∂ν, a ∈ A) :
    (∫ a, f a ∂ν) = ∑ a ∈ A, ν.real {a} * f a := by
  let φ (a : ℝ) := ({a} : Set ℝ).indicator f
  calc
    _ = ∫ t, ∑ a ∈ A, φ a t ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with t ht
      rw [Finset.sum_eq_single t]
      · exact (indicator_of_mem (mem_singleton t) f).symm
      · exact fun a _ h => indicator_of_not_mem
          (show t ∉ ({a} : Set ℝ) from h.symm) _
      · exact fun h => (h ht).elim
    _ = ∑ a ∈ A, ∫ t, φ a t ∂ν := integral_finset_sum A
      (fun a _ => hi.indicator (measurableSet_singleton a))
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : φ a = ({a} : Set ℝ).indicator (fun _ => f a) := by
        ext t
        by_cases h : t = a
        · subst t; simp [φ]
        · simp [φ,h]
      rw [e,integral_indicator_const _ (measurableSet_singleton a),smul_eq_mul]

theorem positive_atom_integral (hi : Integrable f ν) (A : Finset ℝ)
    (ha : ∀ᵐ a ∂ν, a ∈ A) :
    (∫ a, f a ∂ν) = ∑ a ∈ A.filter (fun a => 0 < ν.real {a}), ν.real {a} * f a := by
  rw [atom_integral hi A ha]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a h h'
  have h₀ : ν.real {a} = 0 :=
    le_antisymm (not_lt.mp (fun hp => h' (Finset.mem_filter.mpr ⟨h,hp⟩))) measureReal_nonneg
  rw [h₀,zero_mul]

theorem spline_of_expansion (hd : Dom I) (hr : ∀ t ∈ I, 0 < R t)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (A : Finset ℝ) (u : ℝ → ℝ)
    (hA : ∀ a ∈ A, a ∈ I ∧ 0 < u a)
    (he : ∀ t ∈ I, R t = α + β*t + ∑ a ∈ A, u a * min t a) :
    Spline I R (2*A.card + (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0))
      (decide (0 < β)) := by
  refine ⟨α,β,A,u,ha,hb,hA,he,rfl,by simp,?_⟩
  by_contra! h
  have hc : A.card = 0 := by omega
  have hα : α = 0 := le_antisymm (not_lt.mp (fun h' => by rw [if_pos h'] at h; omega)) ha
  have hβ : β = 0 := le_antisymm (not_lt.mp (fun h' => by rw [if_pos h'] at h; omega)) hb
  obtain ⟨t,ht⟩ := hd.nonempty
  have h₀ := hr t ht
  simp [he _ ht,hα,hβ,Finset.card_eq_zero.mp hc] at h₀

end Planar.MT

