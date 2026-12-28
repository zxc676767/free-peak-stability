import BCWFan
import BCFBase
import NICone

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDF
open Dimension ND NP BAP BCF BCW
variable {n : ℕ} {d z u v : ℝ} {F K : Set (Space (n+1))}
  {L : Dual (n+1)} {E : NI.Chart n}

def band (F : Set (Space (n+1))) (L : Dual (n+1)) (d u v : ℝ) :=
  fan F ∩ {x | L x/d ∈ Icc u v}

theorem coordinate (hv : Convex ℝ F) (ha : F.Nonempty)
    (hf : ∀ x∈F, L x=d) (hd : d≠0) {x : Space (n+1)} (hx : x ∈ fan F) :
    L x/d ∈ Icc (0:ℝ) 1 := by
  obtain ⟨y,hy,r,hr,rfl⟩ := rays hv ha hx
  rw [map_smul,smul_eq_mul,hf y hy,mul_div_cancel_right₀ _ hd]
  exact hr

theorem band_compact (hk : IsCompact F) (hv : Convex ℝ F) (ha : F.Nonempty)
    (L : Dual (n+1)) (d u v : ℝ) : IsCompact (band F L d u v) :=
  (fan_compact hk hv ha).inter_right (isClosed_Icc.preimage (L.continuous.div_const d))

theorem band_slice (hv : Convex ℝ F) (ha : F.Nonempty) (hf : ∀ x∈F, L x=d)
    (hd : d≠0) (he : ∀ x, (E x).1=L x) {r : ℝ}
    (hr : r∈Icc (0:ℝ) 1 ∩ Icc u v) :
    slice (E '' band F L d u v) (d*r) = r • tangential E F := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,_⟩,hy⟩
    obtain ⟨z,hz,t,_,rfl⟩ := rays hv ha hx
    rw [map_smul] at hy
    have ht : t*d=d*r := by
      simpa only [Prod.smul_fst,he,hf z hz,smul_eq_mul] using congrArg Prod.fst hy
    rw [mul_comm] at ht
    have heq : t=r := mul_left_cancel₀ hd ht
    subst t
    exact ⟨(E z).2,⟨z,hz,rfl⟩,congrArg Prod.snd hy⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨r • x,⟨?_,?_⟩,?_⟩
  · exact shrink (fan_convex F) (tip F) hr.1 (Set.smul_mem_smul_set (base F hx))
  · change L (r • x)/d ∈ Icc u v
    rw [map_smul,smul_eq_mul,hf x hx,mul_div_cancel_right₀ _ hd]
    exact hr.2
  rw [map_smul]
  exact Prod.ext (by simp only [Prod.smul_fst,he,hf x hx,smul_eq_mul,mul_comm]) rfl

/-- Relative radial coordinate has density proportional to r^n on the
unit interval. The signed face height d is negative here. -/
theorem radial (hk : IsCompact F) (hv : Convex ℝ F) (ha : F.Nonempty)
    (hf : ∀ x∈F, L x=d) (hd : d<0) (he : ∀ x, (E x).1=L x)
    (hj : Jacobian E z) (hz : 0<z) (u v : ℝ) :
    volume.real (band F L d u v) =
    volume.real (tangential E F)/z * (-d) * (∫ r in Icc (0:ℝ) 1 ∩ Icc u v, r^n) := by
  let G := E '' band F L d u v
  have hc := band_compact hk hv ha L d u v
  have heq := (height_integral (hc.image E.continuous)).2.2
  have hw := Measure.integral_comp_mul_left (height G) d
  have ho (r : ℝ) (hr : r ∉ Icc (0:ℝ) 1 ∩ Icc u v) : height G (d*r)=0 := by
    have hs : slice G (d*r)=∅ := by
      refine eq_empty_of_forall_not_mem ?_
      rintro y ⟨x,⟨hx,hr'⟩,hy⟩
      have he' : L x=d*r := (he x).symm.trans (congrArg Prod.fst hy)
      have h : L x/d=r := by rw [he',mul_div_cancel_left₀ _ hd.ne]
      exact hr (h ▸ (show L x/d ∈ Icc (0:ℝ) 1 ∩ Icc u v from
        ⟨coordinate hv ha hf hd.ne hx,hr'⟩))
    rw [height,hs,measureReal_empty]
  have hs : (∫ r in Icc (0:ℝ) 1 ∩ Icc u v, height G (d*r)) =
      (∫ r in Icc (0:ℝ) 1 ∩ Icc u v, r^n) * volume.real (tangential E F) := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc)
    intro r hr
    change height (E '' band F L d u v) (d*r) = _
    rw [height,band_slice hv ha hf hd.ne he hr,NI.smul_volume _ hr.1.1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,hs,abs_inv,abs_of_neg hd,
    smul_eq_mul,heq,hj _ hc] at hw
  apply mul_left_cancel₀ hz.ne'
  apply mul_left_cancel₀ (inv_ne_zero (neg_ne_zero.mpr hd.ne))
  rw [←hw]
  field_simp [hd.ne,hz.ne']
  ring

end Planar.BDF
