import OTBridge
import OUOuter
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}

open OP
variable {F : ℕ → Space (m+2) → ℝ} {E : ℝ} {β : ℕ → ℝ}


def beta (s u v y : ℝ) (f : Space n → ℝ) := profile s f y/secant s u v f y

/-- Conversion from the outer mixed-volume estimate to the pointwise
input required by the integrated boundary inequality. -/
theorem radius_from_aligned {K : Set (Space (m+2))}
    {A B C : ℕ → Set (Space (m+2))} {g : NJ.Dir (m+2) → ℝ} {α : ℕ → ℝ}
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hy : 0<y)
    (ha : Aligned K A B C (fun j => Real.sqrt (V.errorV s (F j))/α j) g)
    (hE : OQ.FiniteTest K 0 2 g E)
    (hx : x∈Ioo (0:ℝ) 1) (hl : Tendsto α atTop (𝓝 x))
    (hc : ∀ᶠ j in atTop, volume.real
      (ON.segment (A j) (beta s u v y (F j) • B j) (α j))≤1) :
    RadiusAt s u v y x E F := by
  have hn : 0<m+2 := by omega
  have hu := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hu
  have ht : Tendsto (fun j => secant s u v (F j) y) atTop (𝓝 (target (m+2) s*T s y)) :=
    hu.comp hf
  have hp := mul_pos (target_pos hs) (T_pos s hy)
  have hb := ((profile_limit hn hs hy).comp hf).div ht hp.ne'
  rw [div_self hp.ne'] at hb
  have hm := (OQ.finite_iff ha.body (OQ.good_two ha.square)).mp hE
  refine ⟨fun j => beta s u v y (F j),?_,
    OU.outer (δ:=fun j => Real.sqrt (V.errorV s (F j))) (β:=fun j => beta s u v y (F j))
      ha hm hx hl hb hc⟩
  filter_upwards [ht.eventually_const_lt hp] with j hj
  exact (mul_div_cancel₀ _ hj.ne').symm

end Planar.OT