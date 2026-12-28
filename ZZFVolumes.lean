import ZUResult

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u y z : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {f q : Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

def adjusted (s u : ℝ) (f q : Space (m+2) → ℝ) (y : ℝ) :=
  (ZU.rad s u y)⁻¹ • HI.slice q (M f) y

def lossVol (s u : ℝ) (f q : Space (m+2) → ℝ) (y : ℝ) :=
  volume.real (sectionAt s u y f) - volume.real (adjusted s u f q y)

theorem one_volume (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0)) (hy : 0<y)
    (hv : Tendsto (fun j => (volume.real (level (G j) y) -
      volume.real (HI.slice (g j) (M (G j)) y))/(l j*d j)) atTop (𝓝 0)) :
    Tendsto (fun j => lossVol s (l j) (G j) (g j) y/(l j*d j)) atTop (𝓝 0) := by
  have h := (((ZU.rad_limit s y hl').inv₀ (T_pos s hy).ne').pow (m+2)).mul hv
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have hh := (inv_pos.mpr (ZU.rad_pos s (hl j) hy)).le
  change (ZU.rad s (l j) y)⁻¹^(m+2)*_ =
    (volume.real ((ZU.rad s (l j) y)⁻¹ • level (G j) y) -
      volume.real ((ZU.rad s (l j) y)⁻¹ • HI.slice (g j) (M (G j)) y))/(l j*d j)
  rw [NI.smul_volume _ hh,NI.smul_volume _ hh,←mul_sub,mul_div_assoc]

theorem gap_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hy : 0<y) (hyz : y<z)
    (hv : ∀ t>0, Tendsto (fun j => (volume.real (level (G j) t) -
      volume.real (HI.slice (g j) (M (G j)) t))/(l j*d j)) atTop (𝓝 0)) :
    Tendsto (fun j => (volume.real (adjusted s (l j) (G j) (g j) y) -
      volume.real (adjusted s (l j) (G j) (g j) z))/(l j*d j)) atTop (𝓝 0) := by
  have hz' := hy.trans hyz
  have hu := (ZU.drift_limit hk hz hf hr hd hd' hl hG hy hz' h₀).mul
    (ZU.shift_limit s hl' hy hz')
  have h := (hu.sub (one_volume (s:=s) hl hl' hy (hv y hy))).add
    (one_volume (s:=s) hl hl' hz' (hv z hz'))
  rw [zero_mul,sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have hh : 0< ZU.shift s (l j) y z := by
    exact pos_of_mul_pos_right (ZU.step_pos s (hl j) (hd j) hy hyz) (mul_pos (hl j) (hd j)).le
  dsimp only [ZU.drift,lossVol,ZU.step]
  rw [←div_div,div_mul_cancel₀ _ hh.ne',←sub_div,←add_div]
  ring

end Planar.ZZ
