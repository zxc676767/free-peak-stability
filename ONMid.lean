import ONFinite

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : Set (Space (m+2))} {δ : ℝ}

theorem power (n : ℕ) (ha : 1≤a) : (2*a-1)^n-1≤2^n*(a^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)
    have h₁ := mul_le_mul_of_nonneg_left ih (by linarith : 0≤2*a-1)
    have h₂ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ha)
    have h₃ := mul_nonneg (show 0≤(2:ℝ)^n by positivity) (sub_nonneg.mpr (one_le_pow₀ (n:=n) ha))
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [h₁,h₂,h₃]

namespace Data
variable (G : Data U V)
include G

theorem midpoint_bound (hU : volume.real U=1) (hV : volume.real V=1)
    (ht : t∈Icc (0:ℝ) 1) :
    |volume.real (segment U V t)-1| ≤
      2^(m+2)*(volume.real (segment U V (1/2))-1) := by
  have h₀ : size U V 0=1 := by simpa [chord] using G.unit_chord hU hV 0
  have h₁ : size U V 1=1 := by simpa [chord] using G.unit_chord hU hV 1
  have hm := G.unit_size hU hV (show (1/2:ℝ)∈Ioo (0:ℝ) 1 by constructor <;> norm_num)
  have hlow : 1≤size U V t := by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,h₀]
    rcases ht.2.eq_or_lt with hh|hh
    · rw [hh,h₁]
    exact G.unit_size hU hV ⟨he,hh⟩
  have high : size U V t ≤ 2*size U V (1/2)-1 := by
    rcases lt_trichotomy t (1/2) with h|h|h
    · have hu := G.H.gap ht.1 le_rfl (show (1/2:ℝ)∈Ioo t 1 from ⟨h,by norm_num⟩)
      rw [chord,h₁,div_le_iff₀ (by linarith : 0<1-t)] at hu
      linarith only [hu,mul_nonneg ht.1 (sub_nonneg.mpr hm)]
    · rw [h]
      linarith
    have hu := G.H.gap le_rfl ht.2 (show (1/2:ℝ)∈Ioo 0 t from ⟨by norm_num,h⟩)
    rw [chord,h₀,div_le_iff₀ (by linarith : 0<t-0)] at hu
    linarith only [hu,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm)]
  have he (r : ℝ) : size U V r^(m+2)=volume.real (segment U V r) :=
    CX.rroot measureReal_nonneg (by omega)
  rw [←he,←he,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hlow))]
  exact (sub_le_sub_right (pow_le_pow_left₀ (zero_le_one.trans hlow) high _) _).trans (power _ hm)

end Data

end Planar.ON
