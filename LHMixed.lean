import LHBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

theorem mixed_lower {A B : Set (Space 2)} (hA : Body A) (hB : Body B) :
    Real.sqrt (volume.real A)*Real.sqrt (volume.real B) ≤ mixed A B := by
  have base {C D : Set (Space 2)} (hc : Body C) (hd : Body D)
      (hz : volume.real D=0) : 0≤mixed C D := by
    obtain ⟨d,hd'⟩ := hd.nonempty
    have hs : (fun x => d+x) '' C ⊆ C+D := by
      rintro _ ⟨x,hx,rfl⟩
      change d+x ∈ C+D
      rw [add_comm d x]
      exact Set.add_mem_add hx hd'
    have hl := measureReal_mono (μ:=volume) hs (hc.add hd).compact.measure_lt_top.ne
    rw [PR.vol_translate] at hl
    rw [mixed,hz]
    linarith only [hl]
  rcases (measureReal_nonneg (s:=A) (μ:=volume)).eq_or_lt with ha|ha
  · rw [← ha,Real.sqrt_zero,zero_mul,symm]
    exact base hB hA ha.symm
  rcases (measureReal_nonneg (s:=B) (μ:=volume)).eq_or_lt with hb|hb
  · rw [← hb,Real.sqrt_zero,mul_zero]
    exact base hA hB hb.symm
  have h := LA.gap_nonneg (A:=A) (B:=B) ⟨hA.compact,hA.convex,ha⟩ ⟨hB.compact,hB.convex,hb⟩
  unfold LA.gap at h
  linarith only [h]

theorem mixed_nn (hA : Body A) (hB : Body B) : 0≤mixed A B :=
  (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (mixed_lower hA hB)

theorem positive (hA : PR.Solid A) (hB : PR.Solid B) : 0<mixed A B :=
  (mul_pos (Real.sqrt_pos.mpr hA.pos) (Real.sqrt_pos.mpr hB.pos)).trans_le
    (mixed_lower (body hA) (body hB))

theorem mixed_sq (hA : Body A) (hB : Body B) :
    0≤(mixed A B)^2-volume.real A*volume.real B := by
  have h := pow_le_pow_left₀ (by positivity) (mixed_lower hA hB) 2
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt measureReal_nonneg] at h
  exact sub_nonneg.mpr h

theorem polar (hA : Body A) (hB : Body B) (hP : Body P) (ht : 0≤t) :
    0≤ ((mixed A B)^2-volume.real A*volume.real B)
      +2*t*(mixed A B*mixed P B-volume.real B*mixed A P)
      +t^2*((mixed P B)^2-volume.real P*volume.real B) := by
  have h := mixed_sq (hA.add (hP.smul t)) hB
  rw [add hA (hP.smul t) hB,smul hP hB ht,increment hA hP ht] at h
  linarith only [h]

end Planar.LH
