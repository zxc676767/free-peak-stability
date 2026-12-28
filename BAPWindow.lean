import BAPFatou
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {F : Set (Space n)} {e : NI.Chart n}
  {A K U W : Set (Space (n+1))} {a b c t d s z : ℝ}

/-- Prism over a compact subfacet in linear coordinates. The first
coordinate is the chosen contact normal, positive in the outward direction. -/
def window (e : NI.Chart n) (F : Set (Space n)) (a : ℝ) :=
  e ⁻¹' (Icc (-a) a ×ˢ F)

theorem window_props (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a) (e : NI.Chart n) :
    IsCompact (window e F a) ∧ Convex ℝ (window e F a) ∧ 0∈window e F a := by
  have he : window e F a=e.symm '' (Icc (-a) a ×ˢ F) := by
    ext x
    exact ⟨fun h => ⟨e x,h,e.symm_apply_apply x⟩, by
      rintro ⟨y,hy,rfl⟩
      rw [window,mem_preimage,e.apply_symm_apply];exact hy⟩
  refine ⟨he.symm ▸ (isCompact_Icc.prod hf).image e.symm.continuous,?_,?_⟩
  · exact ((convex_Icc (-a) a).prod hv).linear_preimage e.toLinearEquiv.toLinearMap
  rw [window,mem_preimage,map_zero]
  exact ⟨⟨neg_nonpos.mpr ha.le,ha.le⟩,hz⟩

theorem window_flat (hv : Convex ℝ F) (hz : 0∈F) (ha : 0<a)
    (hk : ∀ x∈window e F a, x∈K ↔ (e x).1≤0) :
    Flat (window e F a) K := by
  have hc : Convex ℝ (window e F a) :=
    ((convex_Icc (-a) a).prod hv).linear_preimage e.toLinearEquiv.toLinearMap
  have h₀ : 0∈window e F a := by
    rw [window,mem_preimage,map_zero]
    exact ⟨⟨neg_nonpos.mpr ha.le,ha.le⟩,hz⟩
  intro x hx r hr
  rw [hk _ (shrink hc h₀ (Ioc_subset_Icc_self hr) (Set.smul_mem_smul_set hx)),hk x hx,
    map_smul,Prod.smul_fst,smul_eq_mul]
  exact ⟨fun ht => le_of_not_gt fun hp => not_lt_of_ge ht (mul_pos hr.1 hp),
    fun ht => mul_nonpos_of_nonneg_of_nonpos hr.1.le ht⟩

def Jacobian (e : NI.Chart n) (z : ℝ) :=
  ∀ K : Set (Space (n+1)), IsCompact K → volume.real (e '' K) = z*volume.real K

theorem mass_in_window (he : Jacobian e z) (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a) (ht : t∈Ioc (0:ℝ) 1) (hb : b∈Icc (-(t*a)) (t*a))
    (hu : IsCompact U) (hx : ∀ x∈window e F a, x∈U ↔ (e x).1≤b) :
    z*volume.real ((t • window e F a)∩U) = (b+t*a)*(t^n*volume.real F) := by
  obtain ⟨hc,hv',hz'⟩ := window_props hf hv hz ha e
  have hs := shrink hv' hz' (Ioc_subset_Icc_self ht)
  have heq : e '' ((t • window e F a)∩U)=Icc (-(t*a)) b ×ˢ (t • F) := by
    ext p
    constructor
    · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
      have hu' := (hx x (hs h₁)).mp h₂
      obtain ⟨y,hy,rfl⟩ := h₁
      change (e y).1∈Icc (-a) a ∧ (e y).2∈F at hy
      refine ⟨⟨?_,hu'⟩,?_⟩
      · rw [map_smul,Prod.smul_fst,smul_eq_mul,←mul_neg]
        exact mul_le_mul_of_nonneg_left hy.1.1 ht.1.le
      rw [map_smul,Prod.smul_snd]
      exact Set.smul_mem_smul_set hy.2
    rintro ⟨⟨hl,hr⟩,⟨y,hy,he'⟩⟩
    let x := e.symm (p.1/t,y)
    have he₁ : e x=(p.1/t,y) := e.apply_symm_apply _
    have h₁ : x∈window e F a := by
      rw [window,mem_preimage,he₁]
      exact ⟨⟨(le_div_iff₀ ht.1).mpr (by rwa [neg_mul,mul_comm]),
        (div_le_iff₀ ht.1).mpr ((hr.trans hb.2).trans_eq (mul_comm ..))⟩,hy⟩
    have he₂ : e (t • x) = p := by
      rw [map_smul,he₁]
      exact Prod.ext (mul_div_cancel₀ _ ht.1.ne') he'
    have hm : t • x ∈ t • window e F a := Set.smul_mem_smul_set h₁
    exact ⟨_,⟨hm,(hx _ (hs hm)).mpr (by rw [he₂];exact hr)⟩,he₂⟩
  rw [←he _ ((hc.smul t).inter hu),heq,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hb.1),sub_neg_eq_add,NI.smul_volume _ ht.1.le]

theorem probe_window (he : Jacobian e z) (hz' : 0<z) (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a) (ht : t∈Ioc (0:ℝ) 1) (hb : b∈Icc (-(t*a)) (t*a))
    (hk : IsCompact K) (ho : ∀ x∈window e F a, x∈K ↔ (e x).1≤0)
    (hu : IsCompact U) (hx : ∀ x∈window e F a, x∈U ↔ (e x).1≤b) (d : ℝ) :
    probe (window e F a) K U d t = volume.real F/z*(b/d)*t^n := by
  have ht' := (mul_pos ht.1 ha).le
  have h₁ := mass_in_window he hf hv hz ha ht hb hu hx
  have h₂ := mass_in_window he hf hv hz ha ht ⟨neg_nonpos.mpr ht',ht'⟩ hk ho
  unfold probe
  apply mul_left_cancel₀ hz'.ne'
  rw [←mul_div_assoc,mul_sub,h₁,h₂]
  rw [show z*(volume.real F/z*(b/d)*t^n) =
    (z*(volume.real F/z))*(b/d)*t^n by ring,mul_div_cancel₀ _ hz'.ne']
  ring

end Planar.BAP
