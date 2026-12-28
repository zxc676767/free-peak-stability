import IBFPatch
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

variable {G : LD.Profile (volume : Measure (Space n))} {S : Set (Space n)}

def surf (K : Set (Space n)) := {x ∈ K | ∃ p ∈ bodyPolar K, p x=1}

def location (G : LD.Profile (volume : Measure (Space n))) (ω : Dir n) : Space n :=
  G.r ω • ω.1

private theorem ray (hs : S ⊆ surf G.body)
    (hr : 0 < G.r ω) (hm : location G ω ∈ G.body)
    (hn : Contact G ω (normal G ω)) (ht : 0 < t) :
    t • ω.1 ∈ NI.cone S ↔ location G ω ∈ S ∧ t ≤ G.r ω := by
  constructor
  · rintro (hz|⟨r,hr',y,hy,he⟩)
    · have h₁ := congrArg (normal G ω) hz
      rw [map_smul,smul_eq_mul,map_zero] at h₁
      have h₂ := (mul_eq_zero.mp h₁).resolve_left ht.ne'
      exact (one_ne_zero ((hn.2.symm.trans (congrArg ((G.r ω)*·) h₂)).trans (mul_zero _))).elim
    obtain ⟨p,hp,hy'⟩ := (hs hy).2
    have hp' : G.r ω * p ω.1 ≤ 1 := by
      simpa only [location,map_smul,smul_eq_mul] using hp _ hm
    have h₁ := congrArg p he
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,hy',mul_one] at h₁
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

theorem cone_mass (hd : 0<n) (hc : IsCompact S) (hs : S ⊆ surf G.body) :
    (∫ ω : Dir n, if location G ω ∈ S then (G.r ω)^n else 0 ∂σ n) =
      (n:ℝ) * volume.real (NI.cone S) := by
  letI : NeZero n := ⟨hd.ne'⟩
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
    rw [show W = _ from rfl,mem_inter_iff,ht.2 r,ray hs hr.1 hr.2.1 hn.1 r.2]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  rw [show Module.finrank ℝ (Space n)=n by simp [Space]]
  by_cases hω : location G ω ∈ S
  · have hsec (r : Ioi (0:ℝ)) :
        bit W (r.1 • ω.1) = bit (Iio (⟨G.r ω,hr.1⟩ : Ioi (0:ℝ))) r := by
      simp only [bit,indicator,hh,hω,true_and,mem_Iio]
      rfl
    simp_rw [hsec]
    rw [bit_mass measurableSet_Iio,radial_mass n hd,if_pos hω,primitive]
    rw [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
  simp [bit,indicator,hh,hω]


def point (K : Set (Space n)) (ω : Dir n) : Space n := OP.reach K ω.1 • ω.1

theorem power_cone (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hc : IsCompact S) (hs : S ⊆ surf K) :
    (∫ ω : Dir n, if point K ω ∈ S then OP.power K ω else 0 ∂σ n) =
      (n:ℝ) * volume.real (NI.cone S) := by
  have h : S ⊆ surf (prof hk h₀).body := by
    change S ⊆ surf (center K 0)
    rwa [OP.center_id]
  have he := cone_mass hn hc h
  change (∫ ω : Dir n, if point (center K 0) ω ∈ S then OP.power (center K 0) ω
      else 0 ∂σ n) = _ at he
  rwa [OP.center_id] at he

variable {D : Set (Dual n)}

theorem patch_ae (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) (D : Set (Dual n)) :
    ∀ᵐ ω ∂σ n, point K ω ∈ patch K p D ↔ nu K 0 ω ∈ D ∧ nu K 0 ω p=1 := by
  filter_upwards [(prof hk h₀).ray,normal_ae (prof hk h₀)] with ω hr hn
  have hx : point K ω ∈ K := by
    have h : point (center K 0) ω ∈ center K 0 := hr.2.1
    rwa [OP.center_id] at h
  have ht (ℓ : Dual n) : Contact (prof hk h₀) ω ℓ ↔
      ℓ ∈ bodyPolar K ∧ ℓ (point K ω)=1 := by
    change (ℓ ∈ bodyPolar (center K 0) ∧ OP.reach (center K 0) ω.1 * ℓ ω.1=1) ↔ _
    rw [OP.center_id, point, map_smul, smul_eq_mul]
  rw [show nu K 0 ω=normal (prof hk h₀) ω from dif_pos ⟨hk,h₀⟩]
  constructor
  · rintro ⟨_,ℓ,hℓ,hL,hp,hω⟩
    rw [← hn.2 ℓ ((ht ℓ).mpr ⟨hL,hω⟩)]
    exact ⟨hℓ,hp⟩
  rintro ⟨h,hp⟩
  obtain ⟨hl,he⟩ := (ht _).mp hn.1
  exact ⟨hx,_,h,hl,hp,he⟩

end Planar.IBF
