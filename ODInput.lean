import ODLevel
import OCFamily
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

def middle (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap) (o : ℕ → Space 2) (u v : ℝ) (i : ℕ) :=
  mix (LU.normalized (F i) u (m i) (o i)) (LU.normalized (F i) v (m i) (o i)) (1/2)

theorem solid_mid {X Y : Set (Space 2)} (hx : PR.Solid X) (hy : PR.Solid Y) :
    PR.Solid (mix X Y (1/2)) := by
  have hv : volume.real ((1/2:ℝ) • X)=(1/2:ℝ)^2*volume.real X := by
    simpa [BL.shell] using BL.shell_vol X (0:Space 2) (by norm_num : (0:ℝ)≤1/2)
  have hx' : PR.Solid ((1/2:ℝ) • X) :=
    ⟨hx.compact.smul _,hx.convex.smul _,by rw [hv];exact mul_pos (by norm_num) hx.pos⟩
  exact LH.thick hx' ((LH.body hy).smul (1-1/2))

theorem weight_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) {Y : ℕ → ℝ} (hy : 0<y)
    (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => weight s u v (offsetF s u v (F j)) (Y j))
      atTop (𝓝 (weight s u v 0 y)) := by
  have ha := (offset_limit (by decide) hs h).comp hf
  have hb := ((T_continuous s).tendsto y).comp hY
  have hd : T s y+0 ≠ 0 := by simpa using (T_pos s hy).ne'
  exact (((((hb.sub_const (T s u)).div_const (T s v-T s u)).const_sub 1).mul
    (ha.const_add (T s u))).div (hb.add ha) hd)

end Planar.OD
