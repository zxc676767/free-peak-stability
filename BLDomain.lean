import BPBase
import BLLower
import BLUniform
import BPChange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

/-- The domain of finite cost is encoded by the positive set.
Outside that set the zero branch is the value at infinite cost. -/
theorem cost_representation (hf : Law s f) :
    ConvexOn ℝ (positive f) (fun x => T s (information f x)) ∧
    IsLeast ((fun x => T s (information f x)) '' positive f) 0 ∧
    (∀ x ∈ positive f, s * T s (information f x) < 1) ∧
    (∀ x, f x = if 0 < f x then M f * psi s (T s (information f x)) else 0) := by
  obtain ⟨z,hz⟩ := hf.attained
  refine ⟨hf.info_cost,⟨⟨z,hf.M_eq.1.trans_eq hz.symm,?_⟩,?_⟩,
    fun x _ => cap_above s _,?_⟩
  · simp [information,hz,div_self hf.M_eq.1.ne',T_zero]
  · rintro _ ⟨x,hx,rfl⟩
    exact (T_zero s).symm.trans_le ((T_strict s).monotone
      (Real.log_nonneg ((one_le_div hx).mpr (hf.M_eq.2 x))))
  intro x
  split
  next hx =>
    rw [psi,time_T,information,Real.exp_neg,Real.exp_log (div_pos hf.M_eq.1 hx),
      inv_div,mul_div_cancel₀ _ hf.M_eq.1.ne']
  next hx => exact le_antisymm (not_lt.mp hx) (hf.nonneg _)

/-- A flat part of a profile gives equality of the closed bodies. -/
theorem plateau (hf : Law s f) {x y : ℝ} (hy : 0 < y) (hxy : x ≤ y)
    (he : volume.real (level f x) = volume.real (level f y)) :
    level f x = level f y :=
  (hf.level_eq hy (hf.level_compact x) (PR.nested hf hxy) he.ge).symm

theorem admissible_mean (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    mean f ∈ Icc 0 (Center.mu n s) :=
  ⟨mean_nonneg hf,(hf.moments hn hs).2.2⟩

theorem mean_range (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k) :
    {m | ∃ f : Space n → ℝ, Law s f ∧ M f = k ∧ mean f = m} = Icc 0 (Center.mu n s) := by
  ext m
  constructor
  · rintro ⟨f,hf,_,rfl⟩
    exact admissible_mean hf hn hs
  rintro ⟨h₁,h₂⟩
  obtain ⟨⟨f,hf,hk₁,e,_⟩,⟨g,hg,hk₂,d,_⟩⟩ := endpoints hn hs hk
  rcases h₁.eq_or_lt with h|h
  · exact ⟨f,hf,hk₁,e.trans h⟩
  rcases h₂.eq_or_lt with h'|h'
  · exact ⟨g,hg,hk₂,d.trans h'.symm⟩
  obtain ⟨a,⟨⟨ha,_⟩,he⟩,_⟩ := low_match hn hs (show m ∈ Ioo 0 (Center.mu n s) from ⟨h,h'⟩)
  obtain ⟨l,hl,hlk,_,hlm,_⟩ := realize hn hs hk (low_arc s ha)
  exact ⟨l,hl,hlk,hlm.trans he⟩

end Planar.BL
