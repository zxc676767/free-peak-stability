import ODResult
import NICone

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

def location (G : Profile₂) (ω : Dir 2) : Space 2 := G.r ω • ω.1

def facet (G : Profile₂) (p : Dual 2) := {x ∈ G.body | p x = 1}

theorem normal_iff (hp : p ∈ bodyPolar G.body) :
    ∀ᵐ ω ∂σ 2, normal G ω = p ↔ location G ω ∈ facet G p := by
  filter_upwards [G.ray,normal_ae G] with ω hr hn
  constructor
  · intro he
    refine ⟨hr.2.1,?_⟩
    rw [location,map_smul,smul_eq_mul,← he]
    exact hn.1.2
  intro hx
  apply Eq.symm
  apply hn.2
  refine ⟨hp,?_⟩
  simpa only [location,map_smul,smul_eq_mul] using hx.2

theorem facet_compact (G : Profile₂) (p : Dual 2) : IsCompact (facet G p) :=
  G.hk.inter_right (isClosed_eq p.continuous continuous_const)

private theorem ray (hp : p ∈ bodyPolar G.body) (hs : S ⊆ facet G p)
    (hr : 0 < G.r ω) (hm : location G ω ∈ G.body)
    (hn : Contact G ω (normal G ω)) (ht : 0 < t) :
    t • ω.1 ∈ NI.cone S ↔ location G ω ∈ S ∧ t ≤ G.r ω := by
  have hp' : G.r ω * p ω.1 ≤ 1 := by
    simpa only [location,map_smul,smul_eq_mul] using hp _ hm
  constructor
  · rintro (hz|⟨r,hr',y,hy,he⟩)
    · have h₁ := congrArg (normal G ω) hz
      rw [map_smul,smul_eq_mul,map_zero] at h₁
      have h₂ := (mul_eq_zero.mp h₁).resolve_left ht.ne'
      exact (one_ne_zero ((hn.2.symm.trans (congrArg ((G.r ω)*·) h₂)).trans (mul_zero _))).elim
    have h₁ := congrArg p he
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,(hs hy).2,mul_one] at h₁
    have h₂ := congrArg (normal G ω) he
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₂
    have h₃ : r * G.r ω = t := by
      apply le_antisymm
      · rw [h₁,mul_assoc,mul_comm (p _)]
        exact mul_le_of_le_one_right ht.le hp'
      apply le_of_mul_le_mul_right _ (show 0 < normal G ω ω.1 from
        pos_of_mul_pos_right (hn.2.symm ▸ zero_lt_one) hr.le)
      rw [mul_assoc,hn.2,mul_one,← h₂]
      exact mul_le_of_le_one_right hr'.1 (hn.1 _ (hs hy).1)
    have h₄ : r ≠ 0 := fun h => ht.ne' (by rw [← h₃,h,zero_mul])
    have h₅ : y = location G ω := by
      apply smul_right_injective _ h₄
      change r • y = r • location G ω
      rw [he,location,smul_smul,h₃]
    exact ⟨h₅ ▸ hy,h₃.symm.trans_le (mul_le_of_le_one_left hr.le hr'.2)⟩
  rintro ⟨hy,htr⟩
  exact Or.inr ⟨t/G.r ω,⟨(div_pos ht hr).le,(div_le_one hr).mpr htr⟩,
    _,hy,by rw [location,smul_smul,div_mul_cancel₀ _ hr.ne']⟩

theorem cone_mass (hp : p ∈ bodyPolar G.body) (hc : IsCompact S) (hs : S ⊆ facet G p) :
    (∫ ω : Dir 2, if location G ω ∈ S then (G.r ω)^2 else 0 ∂σ 2) =
      2 * volume.real (NI.cone S) := by
  have hk := NI.compact_cone hc
  have hsub : NI.cone S ⊆ G.body := by
    rintro _ (rfl|⟨t,ht,y,hy,rfl⟩)
    · exact interior_subset G.hi
    simpa only [smul_zero,zero_add] using G.hc (interior_subset G.hi) (hs hy).1
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let W := NI.cone S ∩ interior G.body
  have hw : MeasurableSet W := hk.measurableSet.inter isOpen_interior.measurableSet
  have he : volume.real (NI.cone S) = ∫ x, bit W x := by
    rw [← bit_mass hk.measurableSet]
    apply integral_congr_ae
    filter_upwards [bit_interior_ae G] with x hx
    by_cases h : x ∈ NI.cone S
    · simpa [bit,indicator,W,h,hsub h] using hx
    simp [bit,W,h]
  rw [he,polar_integral (bit_int hw ((measure_mono inter_subset_left).trans_lt hk.measure_lt_top)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gauge_ray G,G.ray,normal_ae G] with ω ht hr hn
  have hh (r : Ioi (0:ℝ)) : (r.1 • ω.1 ∈ W) ↔
      location G ω ∈ S ∧ r.1 < G.r ω := by
    rw [show W = _ from rfl,mem_inter_iff,ht.2 r,ray hp hs hr.1 hr.2.1 hn.1 r.2]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  rw [show Module.finrank ℝ (Space 2)=2 by simp [Space]]
  by_cases hω : location G ω ∈ S
  · have hsec (r : Ioi (0:ℝ)) :
        bit W (r.1 • ω.1) = bit (Iio (⟨G.r ω,hr.1⟩ : Ioi (0:ℝ))) r := by
      simp only [bit,indicator,hh,hω,true_and,mem_Iio]
      rfl
    simp_rw [hsec]
    rw [bit_mass measurableSet_Iio,radial_mass 2 (by decide),if_pos hω,primitive]
    norm_num
    ring
  simp [bit,indicator,hh,hω]

end Planar.PJ
