import BEHFirst
import BGEqual
import MDResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

theorem sum_bound (hk : PR.Solid K) (hv : volume.real K=1) (hx : PR.Solid X)
    (ht : 0<t) (hz : BEM.lin K X/((m+2:ℕ):ℝ)≤M) :
    volume.real (K+t • X)≤(1+t*M)^(m+2) := by
  have hu := BEH.first hk (BEF.sum_solid hk hx ht.le)
  rw [hv,Real.one_rpow,one_pow,one_mul,BEM.add hk hk (solid_scaled hx ht),
    (BEM.basis hk hx).1,hv,mul_one,(BEM.scale hk hx ht).1,add_div,div_self (by positivity),
    mul_div_assoc] at hu
  have he := hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz ht.le))
  have hw := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) he (m+2)
  rw [BEH.root_pow (by omega : 0<m+2) measureReal_nonneg] at hw
  exact hw

/-- Two translates of the unit-volume body cannot be disjoint inside
a sum of volume less than two. This avoids a separate diameter inequality. -/
theorem radius_bound (hk : PR.Solid K) (hv : volume.real K=1)
    (hr : K⊆closedBall 0 R) (hx : PR.Solid X) (h₀ : 0∈X)
    (ht : 0<t) (hu : volume.real (K+t • X)<2) : X⊆closedBall 0 ((R+R)/t) := by
  intro x hxx
  let D := (fun y => t • x+y) '' K
  have hd : IsCompact D := hk.compact.image (continuous_const.add continuous_id')
  have he : ¬ Disjoint K D := by
    intro hdis
    have hsub : K ∪ D⊆K+t • X := by
      refine union_subset ?_ ?_
      · intro y hy
        exact ⟨y,hy,_,⟨0,h₀,rfl⟩,by simp⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y,hy,_,⟨x,hxx,rfl⟩,add_comm _ _⟩
    have h := measureReal_mono (μ:=volume) hsub (hk.compact.add (hx.compact.smul t)).measure_lt_top.ne
    rw [measureReal_union hdis hd.measurableSet hk.compact.measure_lt_top.ne
      hd.measure_lt_top.ne,show volume.real D=volume.real K from PR.vol_translate _ _,hv] at h
    linarith only [h,hu]
  obtain ⟨y,hy,z,hz,he⟩ := not_disjoint_iff.mp he
  have hl := dist_triangle_right y z (0:Space (m+2))
  have hb := hl.trans (add_le_add (mem_closedBall.mp (hr hy)) (mem_closedBall.mp (hr hz)))
  rw [←he,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht.le] at hb
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ ht,mul_comm]
  exact hb

end Planar.BEI
