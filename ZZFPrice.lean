import ZZFAlign
import ZZFVolumes

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u y z : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {f q : Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

def price (s u d : ℝ) (f q : Space (m+2) → ℝ) (y z : ℝ) :=
  (XU.density f q (u*d) y/XT.w (m+2) s y + XU.density f q (u*d) z/XT.w (m+2) s z +
    |(volume.real (adjusted s u f q y) - volume.real (adjusted s u f q z))/(u*d)|) /
    ZU.shift s u y z

theorem one_price (hf : Law s f) (hq : Law s q) {d₀ : ℝ} (hd : 0<d₀)
    (hu : 0<u) (hy : 0<y) :
    delta (sectionAt s u y f) (adjusted s u f q y)/(u*d₀) ≤
      XU.density f q (u*d₀) y/XT.w (m+2) s y := by
  rw [XT.w,XU.density_ratio hf hq (mul_pos hu hd) hy]
  exact XU.raw _ _ (T_pos s hy) hu (mul_pos hu hd)

theorem pick (hs : 0<1+((m+2:ℕ):ℝ)*s) (hf : Law s f) (hq : Law s q)
    (hm : BL.mean q = Center.mu (m+2) s) {d₀ : ℝ} (hd : 0<d₀)
    (hu : 0<u) (hy : 0<y) (hyz : y<z) :
    ∃ w, delta (sectionAt s u y f) (shell (sectionAt s u z f) w 1)/ZU.step s u d₀ y z ≤
      price s u d₀ f q y z := by
  have hz := hy.trans hyz
  have ha (t) : IsCompact (sectionAt s u t f) := (hf.level_compact t).smul _
  obtain ⟨w,hw⟩ := align (by omega) hs hf hq hm (ha y) (ha z)
    (inv_pos.mpr (ZU.rad_pos s hu hy)) (inv_pos.mpr (ZU.rad_pos s hu hz)) y z
  have h := mul_pos hu hd
  have hh : 0<ZU.shift s u y z :=
    pos_of_mul_pos_right (ZU.step_pos s hu hd hy hyz) h.le
  refine ⟨w,?_⟩
  rw [ZU.step,←div_div,price,abs_div,abs_of_pos h]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (div_le_div_of_nonneg_right hw h.le).trans ?_
  rw [add_div,add_div]
  exact add_le_add (add_le_add (one_price hf hq hd hu hy) (one_price hf hq hd hu hz)) le_rfl

theorem price_limit (hs : 0<1+((m+2:ℕ):ℝ)*s) (hl' : Tendsto l atTop (𝓝 0))
    (hy : 0<y) (hyb : y<XT.cut (m+2) s) (hbz : XT.cut (m+2) s<z)
    (hy' : Tendsto (fun j => XU.density (G j) (g j) (l j*d j) y) atTop
      (𝓝 (XT.profile (m+2) s (QC.best Y F) y)))
    (hz' : Tendsto (fun j => XU.density (G j) (g j) (l j*d j) z) atTop
      (𝓝 (XT.profile (m+2) s (QC.best Y F) z)))
    (hv : Tendsto (fun j => (volume.real (adjusted s (l j) (G j) (g j) y) -
      volume.real (adjusted s (l j) (G j) (g j) z))/(l j*d j)) atTop (𝓝 0)) :
    Tendsto (fun j => price s (l j) (d j) (G j) (g j) y z) atTop (𝓝 (QC.best Y F)) := by
  have hyz := hyb.trans hbz
  have hz := hy.trans hyz
  have h := ((hy'.div_const (XT.w (m+2) s y)).add
    (hz'.div_const (XT.w (m+2) s z))).add hv.abs
  rw [XT.profile,indicator_of_mem (mem_Ioi.mpr hy),indicator_of_mem (mem_Ioi.mpr hz),
    abs_zero,add_zero,XT.opt_cross hs _ ⟨hy,hyb.le⟩ hbz] at h
  have hu : 0<(T s y)⁻¹-(T s z)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (T_pos s hz) (T_pos s hy)).mpr (T_strict s hyz))
  have hp := h.div (ZU.shift_limit s hl' hy hz) hu.ne'
  rw [mul_div_cancel_right₀ _ hu.ne'] at hp
  exact hp

end Planar.ZZ
