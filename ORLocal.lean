import ORInner
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON

theorem local_transfer (hx : PR.Solid X) (hz : 0∈interior X)
    (h : Moving X 0 2 f E) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T)
    (hd : ∀ j, 0<δ j) (h₁ : ∀ j, volume.real (S j)=1) (h₂ : ∀ j, volume.real (T j)=1)
    (hl : ∀ κ>0, ∀ τ : ℕ → ℝ, (∀ j, κ≤τ j) → (∀ j, κ≤1-τ j) →
      Tendsto (fun j => error 2 (ON.segment (S j) (T j) (τ j))
        (S j) (T j) 0 (δ j) f) atTop (𝓝 0))
    (hi : t∈Ioo (0:ℝ) 1) (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (δ j) t := by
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
  choose τ hτ hq using fun j => inner_select (hs j) (ht j) (h₁ j) (h₂ j) hr' hv (hd j) hrt
  have hp : 0<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-r)*(1-r-t) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hrt.1)) (sub_pos.mpr hrt.2)
  obtain ⟨c,hc',hc''⟩ := exists_between ((div_lt_iff₀' hp).mpr hr₃)
  have hi' := fun j => Ioo_subset_Ioo hr'.le hv.le (hτ j)
  have h₀ := hl r hr' τ (fun j => (hτ j).1.le) (fun j => by linarith only [(hτ j).2])
  filter_upwards [h.lsc hx hz hs ht hS hT hd hi' h₀ hc''] with j hj
  exact ((div_lt_iff₀' hp).mp hc').trans_le
    ((mul_le_mul_of_nonneg_left hj hp.le).trans (hq j))

end Planar.OR
