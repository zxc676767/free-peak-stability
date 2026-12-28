import NIChart

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND
variable {E : Chart n} {F : Set (Space (n+1))} {a : ℝ}

theorem slice_cone (ha : 0<a) (he : ∀ x∈F, (E x).1=a) (ht : 0<t) (ht' : t≤1) :
    slice (E '' cone F) (a*t) = t • slice (E '' F) a := by
  ext z
  constructor
  · rintro ⟨x,hx,hz⟩
    rcases hx with rfl|⟨r,hr,y,hy,rfl⟩
    · have h : 0=a*t := by simpa using congrArg Prod.fst hz
      exact ((mul_pos ha ht).ne' h.symm).elim
    rw [map_smul] at hz
    have h : r*a=a*t := by simpa only [Prod.smul_fst,he y hy,smul_eq_mul] using congrArg Prod.fst hz
    rw [mul_comm] at h
    have hr' := mul_left_cancel₀ ha.ne' h
    subst r
    exact ⟨(E y).2,⟨y,hy,Prod.ext (he y hy) rfl⟩,congrArg Prod.snd hz⟩
  rintro ⟨w,⟨y,hy,hw⟩,rfl⟩
  refine ⟨t • y,Or.inr ⟨t,⟨ht.le,ht'⟩,y,hy,rfl⟩,?_⟩
  rw [map_smul,hw]
  exact Prod.ext (mul_comm t a) rfl

theorem smul_volume (A : Set (Space n)) (hr : 0≤r) :
    volume.real (r • A) = r^n*volume.real A := by
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [Measure.real,Measure.real,Measure.addHaar_smul_of_nonneg volume hr A,hd,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem cone_volume (hc : IsCompact F) (ha : 0<a) (he : ∀ x∈F, (E x).1=a) :
    volume.real (E '' cone F) =
      a * ((∫ u in Ioc (0:ℝ) 1, u^n) * volume.real (slice (E '' F) a)) := by
  let G := E '' cone F
  have heq := (height_integral ((compact_cone hc).image E.continuous)).2.2
  have hw := Measure.integral_comp_mul_left (height G) a
  rw [abs_of_pos (inv_pos.mpr ha),smul_eq_mul,heq] at hw
  have ho (t : ℝ) (ht : t ∉ Icc (0:ℝ) 1) : height G (a*t)=0 := by
    have hs : slice G (a*t) = ∅ := by
      refine eq_empty_of_forall_not_mem ?_
      rintro z ⟨x,hx,hz⟩
      rcases hx with rfl|⟨r,hr,y,hy,rfl⟩
      · have h : a*t=0 := by simpa using congrArg Prod.fst hz.symm
        rw [(mul_eq_zero.mp h).resolve_left ha.ne'] at ht
        exact ht ⟨le_rfl,zero_le_one⟩
      rw [map_smul] at hz
      have h : r*a=a*t := by simpa only [Prod.smul_fst,he y hy,smul_eq_mul] using congrArg Prod.fst hz
      rw [mul_comm] at h
      exact ht ((mul_left_cancel₀ ha.ne' h) ▸ hr)
    rw [height,hs,measureReal_empty]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,integral_Icc_eq_integral_Ioc] at hw
  apply mul_left_cancel₀ (inv_ne_zero ha.ne')
  rw [inv_mul_cancel_left₀ ha.ne',← hw,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change height (E '' cone F) (a*t) = _
  rw [height,slice_cone ha he ht.1 ht.2,smul_volume _ ht.1.le]

end Planar.NI
