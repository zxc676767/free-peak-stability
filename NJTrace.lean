import NJRadius
import NJShellBound
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

theorem radius_lower (hK : PR.Solid K) (hz : z ∈ interior K) :
    ∃ m > (0:ℝ), ∀ ω, 2*m ≤ radius K z ω := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  refine ⟨r/2,half_pos hr,fun ω => ?_⟩
  rw [show 2*(r/2)=r by ring]
  by_contra! h
  have hy : z+radius K z ω • ω.1 ∈ interior K := by
    apply hb
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (radius_pos hK hz ω).le,norm_eq_of_mem_sphere ω,mul_one]
  have hc : Convex ℝ (center K z) := hK.convex.translate_preimage_right z
  change radius K z ω • ω.1 ∈ center (interior K) z at hy
  rw [← center_int,← gauge_lt_one_iff_mem_interior hc
    (mem_interior_iff_mem_nhds.mp (center_zero hz)),gauge_smul_of_nonneg
      (radius_pos hK hz ω).le,smul_eq_mul,radius,inv_mul_cancel₀
      (LD.gauge_sphere_pos (center_compact hK z) (center_zero hz) ω).ne'] at hy
  exact lt_irrefl _ hy

theorem shell_exists (hK : PR.Solid K) (hz : z ∈ interior K)
    (ht : 0<τ) (hl : ∀ ω, 0 ≤ radius K z ω - 2*τ) :
    ∃ S : Set (Space n), IsCompact S ∧ S.Nonempty ∧ S ⊆ interior K ∧
      ∀ ω, ∀ t∈Ioc (radius K z ω-2*τ) (radius K z ω-τ), z+t • ω.1 ∈ S := by
  let f := fun p : Dir n × ℝ => z+(radius K z p.1-p.2) • p.1.1
  have hc : Continuous f := continuous_const.add (((radius_c hK hz).comp continuous_fst
    |>.sub continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  let S := f '' (univ ×ˢ Icc τ (2*τ))
  have hs : IsCompact S := (isCompact_univ.prod isCompact_Icc).image hc
  refine ⟨insert z S,hs.insert z,insert_nonempty _ _,insert_subset hz ?_,?_⟩
  · rintro _ ⟨⟨ω,t⟩,⟨_,hx⟩,rfl⟩
    exact ray_interior hK hz (sub_nonneg.mpr (hx.2.trans (sub_nonneg.mp (hl ω))))
      (sub_lt_self _ (ht.trans_le hx.1))
  intro ω t hx
  exact mem_insert_of_mem _ ⟨(ω,radius K z ω-t),⟨mem_univ _,by
    change radius K z ω-t ∈ Icc τ (2*τ)
    exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩⟩,
      by simp [f]⟩

def trace (H : Space n → Space n) (S : Set (Space n)) (z : Space n) :=
  onRay H z (radius S z)

theorem trace_c (hF : Continuous F) (hs : PR.Solid S) (hz : z∈interior S) :
    Continuous (trace F S z) :=
  hF.comp (continuous_const.add ((radius_c hs hz).smul continuous_subtype_val))

end Planar.NJ

