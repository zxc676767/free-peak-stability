import YKCore
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

private theorem scalar (u v w r a b c δ : ℝ)
    (hu : u≤w) (hv : v≤w) (hc : 0≤c) (hd : 0<δ) :
    let D := |(u-r)/δ-c*a|+|(v-r)/δ-c*b|
    |(u-v)/δ-c*(a-b)|≤D ∧ |(min u v-r)/δ-c*min a b|≤D ∧
      |(w-r)/δ-c*max a b|≤D+(w-max u v)/δ := by
  intro D
  let U := (u-r)/δ
  let V := (v-r)/δ
  let W := (w-r)/δ
  have h₁ := abs_le.mp (show |U-c*a|≤D from le_add_of_nonneg_right (abs_nonneg _))
  have h₂ := abs_le.mp (show |V-c*b|≤D from le_add_of_nonneg_left (abs_nonneg _))
  have hm : (min u v-r)/δ=min U V ∧ (max u v-r)/δ=max U V := by
    rcases le_total u v with h|h
    · have hh : U≤V := div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le
      rw [min_eq_left h,max_eq_right h,min_eq_left hh,max_eq_right hh]
      exact ⟨rfl,rfl⟩
    have hh : V≤U := div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le
    rw [min_eq_right h,max_eq_left h,min_eq_right hh,max_eq_left hh]
    exact ⟨rfl,rfl⟩
  have h₃ : c*min a b=min (c*a) (c*b) ∧ c*max a b=max (c*a) (c*b) := by
    rcases le_total a b with h|h
    · have hh := mul_le_mul_of_nonneg_left h hc
      rw [min_eq_left h,max_eq_right h,min_eq_left hh,max_eq_right hh]
      exact ⟨rfl,rfl⟩
    have hh := mul_le_mul_of_nonneg_left h hc
    rw [min_eq_right h,max_eq_left h,min_eq_right hh,max_eq_left hh]
    exact ⟨rfl,rfl⟩
  have hl : min (c*a) (c*b)-D ≤ min U V :=
    le_min ((sub_le_sub_right (min_le_left _ _) D).trans (by linarith only [h₁.1]))
      ((sub_le_sub_right (min_le_right _ _) D).trans (by linarith only [h₂.1]))
  have hr : min U V-D ≤ min (c*a) (c*b) :=
    le_min ((sub_le_sub_right (min_le_left _ _) D).trans (by linarith only [h₁.2]))
      ((sub_le_sub_right (min_le_right _ _) D).trans (by linarith only [h₂.2]))
  have hl' : max (c*a) (c*b) ≤ max U V+D :=
    max_le ((show c*a≤U+D by linarith only [h₁.1]).trans (add_le_add_right (le_max_left _ _) _))
      ((show c*b≤V+D by linarith only [h₂.1]).trans (add_le_add_right (le_max_right _ _) _))
  have hr' : max U V ≤ max (c*a) (c*b)+D :=
    max_le ((show U≤c*a+D by linarith only [h₁.2]).trans (add_le_add_right (le_max_left _ _) _))
      ((show V≤c*b+D by linarith only [h₂.2]).trans (add_le_add_right (le_max_right _ _) _))
  have h₄ : (w-max u v)/δ=W-max U V := by unfold W;rw [←hm.2,←sub_div,sub_sub_sub_cancel_right]
  have h₅ := div_nonneg (sub_nonneg.mpr (max_le hu hv)) hd.le
  rw [h₄] at h₅
  rw [hm.1,h₃.1,h₃.2,h₄]
  refine ⟨?_,abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩,?_⟩
  · rw [show (u-v)/δ-c*(a-b)=(U-c*a)-(V-c*b) by
      unfold U V;rw [mul_sub,sub_sub_sub_comm,←sub_div,sub_sub_sub_cancel_right]]
    exact abs_sub _ _
  change |W-max (c*a) (c*b)|≤_
  exact abs_le.mpr ⟨by linarith only [hl',h₅],by linarith only [hr']⟩

def errorAt (A H K : Set (Space n)) (δ : ℝ) (F : Dir n → ℝ) (ω : Dir n) :=
  |(power A ω-power H ω)/δ-(n:ℝ)*power K ω*F ω|

theorem three (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (hw : 0∈interior B)
    (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hd : 0<δ) (C : Set (Space n)) (F G : Dir n → ℝ) (ω : Dir n) :
    let D := errorAt A C K δ F ω + errorAt B C K δ G ω
    errorAt A B K δ (F-G) ω ≤ D ∧ errorAt (A∩B) C K δ (F⊓G) ω ≤ D ∧
    errorAt (upper A B) C K δ (F⊔G) ω ≤ D+excess A B δ ω := by
  have hu := solid ha hb
  have hi := interior_mono (left A B) hz
  have hc : 0≤(n:ℝ)*power K ω := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (ray hk h₀ (dir_nz ω)).1.le _)
  unfold errorAt
  rw [power_meet ha hz hb hw]
  exact scalar _ _ _ _ _ _ _ _ (power_mono ha hz hu hi (left A B) ω)
    (power_mono hb hw hu hi (right A B) ω) hc hd

end Planar.YK
