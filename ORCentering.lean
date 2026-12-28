import ORExpansion
import OPChords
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

theorem pair_swap (h : Pair A B C) : Pair B A C := by
  refine ⟨h.b,h.a,h.c,h.b0,h.a0,h.c0,?_⟩
  rw [h.mid,JS.mix,JS.mix,show (1:ℝ)-1/2=1/2 by norm_num,add_comm]

theorem err_neg (A B C : Set (Space n)) (d : ℝ) (F : Dir n → ℝ) :
    error 2 C B A 0 d (-F) = error 2 C A B 0 d F := by
  unfold error
  apply integral_congr_ae
  filter_upwards with ω
  rw [OQ.loss,OQ.loss,Pi.neg_apply,sq_abs,sq_abs]
  ring

theorem mid_segment (A B : Set (Space n)) :
    JS.mix A B (1/2) = ON.segment A B (1/2) := by
  rw [JS.mix,ON.segment,show (1:ℝ)-1/2=1/2 by norm_num]

def cancellation (S T H : ℕ → Set (Space n)) (δ : ℕ → ℝ) :=
  Tendsto (fun j => (volRadius (S j)+volRadius (T j)-2*volRadius (H j))/δ j)
    atTop (𝓝 0)

theorem unit_radius (ha : volume.real A=1) : volRadius A=1 := by
  rw [volRadius,ha,Real.one_rpow]

theorem aligned_cancel (h : Aligned X S T H δ f) :
    cancellation S T H (fun j => 2*δ j) := by
  obtain ⟨D,hD,hb⟩ := h.deficit
  have hm (j) : H j=ON.segment (S j) (T j) (1/2) := (h.midpoint j).trans (mid_segment _ _)
  have hn : 0<m+2 := by omega
  have hh := h.scale.const_mul (-D)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro j
    have hq := root_growth (show PR.Solid (H j) from hm j ▸
      stable (h.left j) (h.right j) (by constructor <;> norm_num)) (h.left j) hn
    rw [h.unitA j,unit_radius (h.unitA j)] at hq
    have hr : 1≤volRadius (H j) := by
      rw [hm j]
      exact above (h.left j) (h.right j) (h.unitA j) (h.unitB j) (by constructor <;> norm_num)
    have hw : (1:ℝ)≤((m+2:ℕ):ℝ) := by exact_mod_cast hn
    dsimp only
    rw [unit_radius (h.unitA j),unit_radius (h.unitB j),le_div_iff₀ (mul_pos (by norm_num) (h.pos j))]
    linarith only [hq,hb j,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
  intro j
  have hr : 1≤volRadius (H j) := by
    rw [hm j]
    exact above (h.left j) (h.right j) (h.unitA j) (h.unitB j) (by constructor <;> norm_num)
  dsimp only
  rw [unit_radius (h.unitA j),unit_radius (h.unitB j)]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (mul_nonneg (by norm_num) (h.pos j).le)

variable {R : ℕ → Trial m}
theorem recovery_cancel (h : Recovery X 0 2 f E δ R)
    (hx : PR.Solid X) (hu : volume.real X=1) (hd : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0)) :
    cancellation (fun j => (R j).A) (fun j => (R j).B)
      (fun j => ON.segment (R j).A (R j).B (1/2)) δ := by
  have hg := h.gap_at hx hu hd (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num)
  have hh := (hg.mul h₀).mul_const (-2/((m+2:ℕ):ℝ))
  rw [mul_zero,zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [gap,chord_end (R j).G.H.left (R j).G.H.right]
  unfold size volRadius
  have hp := hd j
  field_simp
  ring

end Planar.OR
