import ORResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OP
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON OR


theorem sharp_moving (h : Aligned X S T H δ f)
    (hE : Moving X 0 2 f E) (hi : t∈Ioo (0:ℝ) 1)
    (hl : Tendsto τ atTop (𝓝 t))
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (2*δ j) (τ j) := by
  have hc : Continuous (fun r => ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-r)*(1-r-t)*E) := by fun_prop
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-r)*(1-r-t)*E :=
    (hc.continuousWithinAt.tendsto.eventually_const_lt (by simpa using ha))
  have hv₀ : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  have hv₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), r<t := (gt_mem_nhds hi.1 : Iio t ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds
  have hv₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), r<1-t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hi.2))
  obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := (hv₀.and (hv₁.and (hv₂.and hu))).exists
  have hr' : 0<r := hr
  have hv : 1-r<1 := sub_lt_self _ hr'
  have hrt : t∈Ioo r (1-r) := ⟨hr₁,by linarith only [hr₂]⟩
  have hp : 0<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-r)*(1-r-t) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hrt.1)) (sub_pos.mpr hrt.2)
  obtain ⟨c,hc',hc''⟩ := exists_between ((div_lt_iff₀' hp).mpr hr₃)
  let U := fun j => if τ j∈Ioo r (1-r) then τ j else t
  have hu' (j) : U j∈Ioo r (1-r) := by unfold U;split <;> assumption
  have h₁ := hl.eventually (isOpen_Ioo.mem_nhds hrt)
  have hd (j) := mul_pos (show (0:ℝ)<2 by norm_num) (h.pos j)
  choose φ hφ hq using fun j => inner_select (h.left j) (h.right j)
    (h.unitA j) (h.unitB j) hr' hv (hd j) (hu' j)
  have hh := interior_lsc h hE hr' (fun j => (hφ j).1.le)
    (fun j => by linarith only [(hφ j).2]) hc''
  have hq' := (div_lt_iff₀' hp).mp hc'
  have h₂ := (((((hl.sub_const r).const_mul (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2)).mul
    (hl.const_sub (1-r))).mul_const c)).eventually_const_lt hq'
  filter_upwards [h₁,hh,h₂] with j hj hj' hj''
  have he := hq j
  rw [show U j=τ j by unfold U;rw [if_pos (show τ j∈Ioo r (1-r) from hj)]] at he
  have h₀ : 0<τ j-r := sub_pos.mpr hj.1
  have h₃ : 0<1-r-τ j := sub_pos.mpr hj.2
  exact hj''.trans_le ((mul_le_mul_of_nonneg_left hj' (by positivity)).trans he)

end Planar.OP
