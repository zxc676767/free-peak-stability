import BEFBM
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

theorem mono (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0≤t) (F : NN.Frame l) :
    mass A F ≤ mass (A+t • B) F := by
  obtain ⟨y,hy⟩ := (section_info hb F).nonempty
  have hc := (section_info ha F).compact.add ((section_info hb F).compact.smul t)
  have hi : (fun x => t • y+x) '' sectionAt A F ⊆ sectionAt A F+t • sectionAt B F := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,_,⟨y,hy,rfl⟩,add_comm _ _⟩
  have h := measureReal_mono (μ:=volume) hi hc.measure_lt_top.ne
  rw [PR.vol_translate] at h
  rw [mass,mass,section_add ha hb ht]
  exact div_le_div_of_nonneg_right h F.pos.le

theorem lower (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0≤t)
    (F : NN.Frame l) (hx : 0<mass A F) :
    (1+t*(mass B F/mass A F)^(1/(n:ℝ)))^n*mass A F ≤ mass (A+t • B) F := by
  rcases (mass_nn B F).eq_or_lt with h|h
  · simpa only [←h,zero_div,Real.zero_rpow (show 1/(n:ℝ)≠0 by positivity),
      mul_zero,add_zero,one_pow,one_mul] using mono ha hb ht F
  have hp : 0<volume.real (sectionAt A F) := by
    simpa only [zero_mul] using (lt_div_iff₀ F.pos).mp hx
  have hq : 0<volume.real (sectionAt B F) := by
    simpa only [zero_mul] using (lt_div_iff₀ F.pos).mp h
  have h₁ := section_info ha F
  have h₂ := section_info hb F
  have hv := bm hn ⟨h₁.compact,h₁.convex,hp⟩ ⟨h₂.compact,h₂.convex,hq⟩ ht
  have hna : ((n:ℝ))≠0 := by positivity
  have hu := pow_le_pow_left₀ (by positivity) hv n
  rw [←Real.rpow_mul_natCast measureReal_nonneg,one_div_mul_cancel hna,Real.rpow_one] at hu
  unfold mass
  rw [section_add ha hb ht,div_div_div_cancel_right₀ F.pos.ne',
    Real.div_rpow hq.le hp.le,←mul_div_assoc]
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hu F.pos.le)
  congr 1
  have he : (volume.real (sectionAt A F)^(1/(n:ℝ)))^n=volume.real (sectionAt A F) := by
    rw [←Real.rpow_mul_natCast hp.le,one_div_mul_cancel hna,Real.rpow_one]
  nth_rw 2 [←he]
  rw [←mul_pow,add_mul,one_mul,mul_assoc,div_mul_cancel₀ _
    (Real.rpow_pos_of_pos hp _).ne']

end Planar.BEF
