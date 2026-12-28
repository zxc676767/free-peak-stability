import LDTilt
import LDQuantile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s t c d u r : ℝ}

attribute [local instance] unit_prob

variable {A : ℝ → Set ℝ} {B : ℝ → Set (ℝ × ℝ)} {F L : ℝ → ℝ}
  {β : ℝ} {l : ℝ → ℝ}

theorem fee_neg (s c d l : ℝ) : fee s (-c) (-d) (-l) = fee s c d l := by
  rw [fee_eq,fee_eq]
  congr 1
  ext x
  rw [charge,charge,show -d - -l*T s x = -(d-l*T s x) by ring,abs_neg]
  ring

theorem fee_ge (hs : 0<1+2*s) (h : FG.QuantileData (ν s) (Z s) A F)
    (hc : c ∈ Icc (-1:ℝ) 1) (d l : ℝ) : F c * d ≤ fee s c d l := by
  letI := ν_prob hs
  have he (t : ℝ) : l/((1+2*s)/2)*Z s t = l*T s t := by
    rw [Z,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [fee_eq]
  simpa only [he] using affine_price h hc d (l/((1+2*s)/2))

theorem ordinary_price (hs : 0<1+2*s) (h : FG.QuantileData (ν s) (Z s) A F)
    (hc : c ∈ Icc (-1:ℝ) 1) (h₁ : -F (-c) ≤ β) (h₂ : β ≤ F c) :
    Ordinary s c β := by
  intro d l
  rcases le_total 0 d with hd|hd
  · exact (mul_le_mul_of_nonneg_right h₂ hd).trans (fee_ge hs h hc d l)
  have hf := fee_ge hs h (FG.neg_mem hc) (-d) (-l)
  rw [fee_neg] at hf
  exact (mul_le_mul_of_nonpos_right h₁ hd).trans (by simpa only [mul_neg,neg_mul] using hf)


/-- Pointwise comparison of the two centered quantile signs.  Their
difference changes sign at most once along the radial variable in the
sense needed here, even when the height law has gaps. -/
theorem pivot_sign {y z t r : ℝ} (hy : 0<y) (hz : 0<z)
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < T s t) (hl : Ray l)
    (ha : (t ∈ A c → Z s t < y) ∧ (t ∉ A c → y < Z s t))
    (hb : ((r,t) ∈ B c → W s (r,t) < z) ∧ ((r,t) ∉ B c → z < W s (r,t))) :
    0 ≤ (tilt (B c) c (r,t) - tilt (A c) c t) *
      ((l r - (l (min 1 (z/(2*y))) / min 1 (z/(2*y))) * r) * T s t) := by
  let p := min 1 (z/(2*y))
  have hp : p ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (by positivity),min_le_left _ _⟩
  have hr' := hr.1
  rcases le_total r (z/(2*y)) with h|h
  · have hsub (hA : t ∈ A c) : (r,t) ∈ B c := by
      by_contra hB
      have he := hb.2 hB
      change z < 2*r*Z s t at he
      linarith only [he,mul_lt_mul_of_pos_left (ha.1 hA) (show 0<2*r by positivity),
        (le_div_iff₀ (by positivity : 0<2*y)).mp h]
    refine mul_nonneg (sub_nonneg.mpr ?_) (mul_nonneg (sub_nonneg.mpr
      ((le_div_iff₀ hr').mp (hl.slope hr hp (le_min hr.2 h)))) ht.le)
    by_cases hA : t ∈ A c
    · rw [tilt_on hA,tilt_on (hsub hA)]
    rw [tilt_off hA]
    by_cases hB : (r,t) ∈ B c
    · rw [tilt_on hB]
      linarith
    rw [tilt_off hB]
  have hsub (hB : (r,t) ∈ B c) : t ∈ A c := by
    by_contra hA
    have he := hb.1 hB
    change 2*r*Z s t < z at he
    linarith only [he,mul_lt_mul_of_pos_left (ha.2 hA) (show 0<2*r by positivity),
      (div_le_iff₀ (by positivity : 0<2*y)).mp h]
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_) (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hr').mp (hl.slope hp hr ((min_le_right _ _).trans h)))) ht.le)
  by_cases hB : (r,t) ∈ B c
  · rw [tilt_on hB,tilt_on (hsub hB)]
  rw [tilt_off hB]
  by_cases hA : t ∈ A c
  · rw [tilt_on hA]
    linarith
  rw [tilt_off hA]

theorem pivot_price (hs : 0<1+2*s) (ha : FG.QuantileData (ν s) (Z s) A F)
    (hb : FG.QuantileData (unit.prod (ν s)) (W s) B L)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hl : Ray l) (d : ℝ) :
    ∃ a : ℝ, ∀ᵐ ω ∂unit.prod (ν s),
      tilt (B c) c ω * (-d - (-a/(1+2*s))*W s ω) +
        (l ω.1 - a*ω.1) * (tilt (A c) c ω.2 * T s ω.2) ≤
          charge (-c) (d-l ω.1*T s ω.2) := by
  letI := ν_prob hs
  obtain ⟨y,hy,hA⟩ := ha.split c hc
  obtain ⟨z,hz,hB⟩ := hb.split c hc
  let p := min 1 (z/(2*y))
  let a := l p / p
  refine ⟨a,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae,
    Measure.quasiMeasurePreserving_snd.ae (ν_T_pos s),
    Measure.quasiMeasurePreserving_snd.ae hA,hB] with ω hr ht h₁ h₂
  obtain ⟨r,t⟩ := ω
  have h := pivot_sign (l:=l) (s:=s) (A:=A) (B:=B) hy hz hr ht hl h₁ h₂
  change 0 ≤ (tilt (B c) c (r,t) - tilt (A c) c t) * ((l r-a*r) * T s t) at h
  have hq := tilt_le (B c) (r,t) c (-(d-l r*T s t))
  rw [charge,abs_neg] at hq
  have he : -a/(1+2*s)*W s (r,t) = -a*r*T s t := by
    unfold W Z
    field_simp
    ring
  rw [he,charge]
  dsimp only
  linarith only [h,hq]


theorem tilt_T_zero (hs : 0<1+2*s) (h : FG.QuantileData (ν s) (Z s) A F)
    (hc : c ∈ Icc (-1:ℝ) 1) :
    (∫ t, tilt (A c) c t * T s t ∂ν s) = 0 := by
  have ht := tilt_zero h hc
  have he (t : ℝ) : tilt (A c) c t * Z s t =
      (1+2*s)/2 * (tilt (A c) c t * T s t) := by rw [Z];ring
  simp_rw [he,integral_const_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

theorem wall_negative (hs : 0<1+2*s) (ha : FG.QuantileData (ν s) (Z s) A F)
    (hb : FG.QuantileData (unit.prod (ν s)) (W s) B L)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hl : Ray l) (d : ℝ) :
    L c * (-d) ≤ ∫ r, fee s (-c) d (l r) ∂unit := by
  letI := ν_prob hs
  obtain ⟨a,hp⟩ := pivot_price hs ha hb hc hl d
  have hc' := Ioo_subset_Icc_self hc
  have hu := tilt_mul_int (hb.meas _ hc') c
    ((integrable_const (μ:=unit.prod (ν s)) (-d)).sub (hb.int.const_mul (-a/(1+2*s))))
  have hi : Integrable (fun r => l r - a*r) unit := by
    have hr : Integrable (fun r : ℝ => r) unit :=
      ((continuous_id' : Continuous fun r : ℝ => r).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact hl.integrable.sub (hr.const_mul a)
  have hv := hi.mul_prod (tilt_mul_int (ha.meas _ hc') c (T_int hs))
  rw [wall_eq hs (-c) d hl.integrable]
  refine le_trans ?_ (integral_mono_ae (hu.add hv) (full_int hs (-c) d hl.integrable) hp)
  rw [integral_add' hu hv]
  have he := integral_prod_mul (μ:=unit) (ν:=ν s) (fun r => l r - a*r)
    (fun t => tilt (A c) c t * T s t)
  rw [tilt_T_zero hs ha hc',mul_zero] at he
  rw [he,add_zero]
  exact (tilt_affine hb hc' (-d) (-a/(1+2*s))).symm.le

theorem wall_price (hs : 0<1+2*s) (ha : FG.QuantileData (ν s) (Z s) A F)
    (hb : FG.QuantileData (unit.prod (ν s)) (W s) B L)
    (hc : c ∈ Ioo (-1:ℝ) 1) (h₁ : -L (-c) ≤ β) (h₂ : β ≤ F c) :
    Wall s c β := by
  intro d l hl
  rcases le_total 0 d with hd|hd
  · have h := integral_mono (integrable_const (μ:=unit) (F c*d))
      (fee_ray_int hs c d hl.integrable)
      (fun r => fee_ge hs ha (Ioo_subset_Icc_self hc) d (l r))
    refine (mul_le_mul_of_nonneg_right h₂ hd).trans ?_
    simpa [Measure.real] using h
  have hc' : -c ∈ Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have h := wall_negative hs ha hb hc' hl d
  rw [neg_neg,mul_neg,← neg_mul] at h
  exact (mul_le_mul_of_nonpos_right h₁ hd).trans h

end Planar.LB

