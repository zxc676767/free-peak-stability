import ORMass
import ORNear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

variable {R : ℕ → Trial m}

theorem Trial.polytopes (R : Trial m) : ON.Polytope (unitBody R.A) ∧
    ON.Polytope (unitBody R.B) :=
  ⟨unit_poly R.G.H.left ⟨_,inferInstanceAs (Finite R.G.ι),_,_,R.G.H.endpoints.1.symm⟩,
   unit_poly R.G.H.right ⟨_,inferInstanceAs (Finite R.G.ι),_,_,R.G.H.endpoints.2.symm⟩⟩

theorem Recovery.slope_limit (h : Recovery X ξ k f E δ R)
    (hx : PR.Solid X) (hu : volume.real X=1) (hd : ∀ j, 0<δ j)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => ((m+2:ℕ):ℝ)*
      (size (unitBody (R j).A) (unitBody (R j).B) t-1)/(δ j)^2)
      atTop (𝓝 (factor m t*E)) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have ha := multi_lim hx h₁ h.nearA hu
  have hb := multi_lim hx h₂ h.nearB hu
  obtain ⟨hl,hs⟩ := tilt_lim ha hb t
  have hi := fun j => tilt_mem (multi_pos (h₁ j)) (multi_pos (h₂ j)) ht
  have hg := h.gap_limit hx hu hd hi
  have hf : Continuous (factor m) := by unfold factor;fun_prop
  have hh := hl.mul ((hf.continuousAt.tendsto.comp hs).mul hg)
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Function.comp_apply]
  rw [unit_gap (h₁ j) (h₂ j) ht,mul_div_cancel₀ _ (factor_pos m (hi j)).ne']

/-- The normalized polytopes recover the volume excess itself, with the
same lead coefficient as in the lower estimate. -/
theorem Recovery.excess_limit (h : Recovery X ξ k f E δ R)
    (hx : PR.Solid X) (hu : volume.real X=1) (hd : ∀ j, 0<δ j)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => ON.excess (unitBody (R j).A) (unitBody (R j).B) (δ j) t)
      atTop (𝓝 (factor m t*E)) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have hs := size_limit hx (fun j => unit_solid (h₁ j)) (fun j => unit_solid (h₂ j))
    (unit_near hx h₁ h.nearA hu) (unit_near hx h₂ h.nearB hu) (fun _ => ht)
  rw [hu,Real.one_rpow] at hs
  have hh : Tendsto (fun j => ∑ i ∈ Finset.range (m+2),
      size (unitBody (R j).A) (unitBody (R j).B) t^i) atTop
      (𝓝 (∑ i ∈ Finset.range (m+2), (1:ℝ)^i)) :=
    tendsto_finset_sum _ (fun i _ => hs.pow i)
  have hh' := hh.div_const ((m+2:ℕ):ℝ)
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    div_self (by positivity : ((m+2:ℕ):ℝ)≠0)] at hh'
  have hv := hh'.mul (h.slope_limit hx hu hd ht)
  rw [one_mul] at hv
  exact hv.congr' (Eventually.of_forall fun j => (excess_factor _ _ _ _).symm)

end Planar.OR
