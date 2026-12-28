import ORDerivative
import ORAffine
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

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

variable {R : ℕ → Trial m}

theorem Recovery.mass_speed (h : Recovery X 0 2 f E δ R)
    (hx : PR.Solid X) (hz : 0∈interior X) (hu : volume.real X=1)
    (hf : MemLp f 2 (σ (m+2))) (hd : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => (volRadius (R j).B-volRadius (R j).A)/δ j)
      atTop (𝓝 (drift X f)) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have ht' := Ioo_subset_Icc_self ht
  have hc := fun j => stable (h₁ j) (h₂ j) ht'
  have hh := h.nearA.same h.nearB hx h₁ h₂ ht'
  refine variation (by omega : 0<m+2) hx hz hu hc hh ?_ hd h₀ hf
    (h.trace _ (fun _ => ht)) (recovery_cancel h hx hu hd h₀)
  filter_upwards [centers hx hz h₁ h.nearA,centers hx hz h₂ h.nearB,
    centers hx hz hc hh] with j hj hj' hj''
  exact ⟨h₁ j,h₂ j,hc j,hj,hj',hj'',(mid_segment _ _).symm⟩

theorem Recovery.offset (h : Recovery X 0 2 f E δ R)
    (hx : PR.Solid X) (hz : 0∈interior X) (hu : volume.real X=1)
    (hf : MemLp f 2 (σ (m+2))) (hd : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0)) (_ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => (multiplier (R j).B-multiplier (R j).A)/
      lam (multiplier (R j).A) (multiplier (R j).B) t/δ j)
      atTop (𝓝 (-drift X f)) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have ha := multi_lim hx h₁ h.nearA hu
  have hb := multi_lim hx h₂ h.nearB hu
  obtain ⟨hl,_⟩ := tilt_lim ha hb t
  have hh := (h.mass_speed hx hz hu hf hd h₀).neg.mul ((ha.mul hb).div hl one_ne_zero)
  rw [one_mul,div_one,mul_one] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Pi.div_apply]
  have hα := vol_pos (h₁ j)
  have hβ := vol_pos (h₂ j)
  generalize lam _ _ _ = r
  unfold multiplier
  rw [show (volRadius (R j).B)⁻¹-(volRadius (R j).A)⁻¹ =
    -(volRadius (R j).B-volRadius (R j).A)*((volRadius (R j).A)⁻¹*(volRadius (R j).B)⁻¹) by
      field_simp;ring_nf;simp]
  ring

end Planar.OR
