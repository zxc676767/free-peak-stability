import ORGap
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

def lam (a b t : ℝ) := (1-t)*a+t*b
def tilt (a b t : ℝ) := t*b/lam a b t

theorem lam_pos (ha : 0<a) (hb : 0<b) (ht : t∈Ioo (0:ℝ) 1) :
    0<lam a b t := add_pos (mul_pos (sub_pos.mpr ht.2) ha) (mul_pos ht.1 hb)

theorem tilt_mem (ha : 0<a) (hb : 0<b) (ht : t∈Ioo (0:ℝ) 1) :
    tilt a b t∈Ioo (0:ℝ) 1 := by
  have hl := lam_pos ha hb ht
  exact ⟨div_pos (mul_pos ht.1 hb) hl,
    (div_lt_one hl).mpr (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr ht.2) ha))⟩

theorem tilt_lim {α β : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 1))
    (hβ : Tendsto β atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun j => lam (α j) (β j) t) atTop (𝓝 1) ∧
    Tendsto (fun j => tilt (α j) (β j) t) atTop (𝓝 t) := by
  have hl : Tendsto (fun j => lam (α j) (β j) t) atTop (𝓝 1) := by
    simpa only [mul_one,sub_add_cancel,lam] using
      (hα.const_mul (1-t)).add (hβ.const_mul t)
  exact ⟨hl,by simpa only [mul_one,div_one,tilt] using
    (hβ.const_mul t).div hl one_ne_zero⟩

theorem tilt_segment (A B : Set (Space n))
    (ha : 0<a) (hb : 0<b) (ht : t∈Ioo (0:ℝ) 1) :
    ON.segment (a • A) (b • B) t = lam a b t • ON.segment A B (tilt a b t) := by
  have hl := lam_pos ha hb ht
  have h₁ : lam a b t*(tilt a b t)=t*b := mul_div_cancel₀ _ hl.ne'
  have h₂ : lam a b t*(1-tilt a b t)=(1-t)*a := by
    rw [mul_sub,mul_one,h₁,lam,add_sub_cancel_right]
  unfold ON.segment
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,Set.smul_mem_smul_set hu,_,Set.smul_mem_smul_set hv,rfl⟩,?_⟩
    dsimp only
    rw [smul_add,smul_smul,smul_smul,h₂,h₁,smul_smul,smul_smul]
  rintro ⟨_,⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,Set.smul_mem_smul_set (Set.smul_mem_smul_set hu),
    _,Set.smul_mem_smul_set (Set.smul_mem_smul_set hv),?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,smul_smul,smul_smul,h₂,h₁]

end Planar.OR
