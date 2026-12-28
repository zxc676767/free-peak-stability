import OPUndo
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


open LK LT LU JGTV ND Ref
variable {m : ℕ} {s u v y c a E : ℝ} {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o : Space n}


def bracket (s u v y : ℝ) := (T s v-T s y)/(T s v-T s u)
def alpha (s u v c y : ℝ) := bracket s u v y*(T s u+c)/(T s y+c)

theorem bracket_inside (h : Roots n s u v) (hy : y∈Ioo u v) :
    bracket s u v y∈Ioo (0:ℝ) 1 := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  exact ⟨div_pos (sub_pos.mpr (T_strict s hy.2)) hd,
    (div_lt_one hd).mpr (sub_lt_sub_left (T_strict s hy.1) _)⟩

theorem alpha_inside (h : Roots n s u v) (hy : y∈Ioo u v) (hc : 0≤c) :
    alpha s u v c y∈Ioo (0:ℝ) 1 := by
  obtain ⟨hp,hq⟩ := bracket_inside h hy
  have h₁ := add_pos_of_pos_of_nonneg (T_pos s h.lo) hc
  have h₂ := add_lt_add_left (T_strict s hy.1) c
  have h₄ : T s u+c<T s y+c := by linarith only [h₂]
  have h₅ := h₁.trans h₄
  exact ⟨div_pos (mul_pos hp h₁) h₅,
    (div_lt_one h₅).mpr ((mul_lt_of_lt_one_left h₁ hq).trans h₄)⟩

theorem alpha_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hy : 0<y) :
    Tendsto (fun f => alpha s u v (offsetF s u v f) y)
      (near n s) (𝓝 (alpha s u v 0 y)) := by
  have ht := offset_limit hn hs h
  exact ((ht.const_add (T s u)).const_mul (bracket s u v y)).div (ht.const_add (T s y)) (by simpa using (T_pos s hy).ne')

theorem alpha_volume (h : Roots n s u v) (hf : Law s f) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (hy : y∈Ioo u v) :
    volume.real (mix (H s u v f 0 u) (H s u v f 0 v) (alpha s u v (offsetF s u v f) y)) ≤
      volume.real (H s u v f 0 y) := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  obtain ⟨hp,hq⟩ := bracket_inside h hy
  have ht := MT.T_mem s (h.lo.trans hy.1)
  have ht' := HG.body_solid hf (scale_pos hf hk) hc (0 : Space n) ht
  refine measureReal_mono ?_ ht'.compact.measure_lt_top.ne
  have hu : bracket s u v y*T s u+(1-bracket s u v y)*T s v=T s y := by
    unfold bracket
    field_simp
    ring
  have hw := HG.body_mix hf hc (JGTV.scale s u v f) (0 : Space n) (MT.T_mem s h.lo)
    (MT.T_mem s (h.lo.trans h.hi)) ht hp.le hq.le hu
  rintro _ ⟨_,⟨p,hp',rfl⟩,_,⟨q,hq',rfl⟩,rfl⟩
  exact hw p hp' q hq'

end Planar.OP
