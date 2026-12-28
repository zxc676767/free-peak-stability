import ODCommon
import VFreeLimit
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


open BP V.Free
def clockAt (s u v : ℝ) (f : Space 2 → ℝ) := BP.time (-s) (offsetF s u v f)

def amount (s u v : ℝ) (f : Space 2 → ℝ) (d : ℝ) :=
  (slopeF s u v f)^2 * Real.exp ((1+2*s)*d) * BP.moment 2 (T s) 0

theorem exp_split (s d : ℝ) :
    Real.exp ((1+2*s)*d)=Real.exp d * Real.exp (s*d)^2 := by
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem zero_lost (s : ℝ) : lost 2 s 0=0 := by
  simp [lost,V.Flat.small,BP.time]

theorem amount_eq (hs : 0<1+((2:ℕ):ℝ)*s) (hc : 0≤offsetF s u v f₀)
    (hc' : -s*offsetF s u v f₀<1) :
    JS.mass s u v f₀ = (1-lost 2 s (offsetF s u v f₀)) *
      amount s u v f₀ (clockAt s u v f₀) := by
  unfold amount clockAt JS.mass JS.secant JS.model
  rw [moment_scale,exp_split]
  rcases hc.eq_or_lt with hh|hh
  · rw [← hh,zero_lost,V.high_zero]
    simp [BP.time]
  have h₁ := MT.time_pos (show offsetF s u v f₀∈BP.interval (-s) from ⟨hh,hc'⟩)
  have h₂ := V.Free.mass_scale hs h₁
  rw [T_time (show offsetF s u v f₀∈BP.interval (-s) from ⟨hh,hc'⟩)] at h₂
  rw [← h₂]
  unfold V.Flat.retain lost
  ring

theorem lost_bound (s : ℝ) :
    ∃ C>0, ∀ᶠ c in 𝓝 (0:ℝ), 0≤c → |lost 2 s c|≤C*c^3 := by
  let m := (1 / moment 2 (T s) 0) / (((2:ℕ):ℝ)+1)
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lost_limit 2 s).abs.eventually_lt_const (lt_add_one |m|))
  refine ⟨|m|+1,by positivity,?_⟩
  filter_upwards [eventually_lt_nhds hb] with c hc
  intro hc'
  rcases hc'.eq_or_lt with rfl|hp
  · simp [zero_lost]
  have ht : |lost 2 s c/c^3| < |m|+1 := hh (show c∈Ioo 0 b from ⟨hp,hc⟩)
  rw [abs_div,abs_of_pos (pow_pos hp 3)] at ht
  exact ((div_lt_iff₀ (pow_pos hp 3)).mp ht).le

end Planar.OD
