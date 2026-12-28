import LPBound

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B : Set (Space 2)} {R p k g : ℝ}

open ND BP Ref CX JS JGTV
variable {s u v ε : ℝ}

/-- A single normalized surface for each actual upper level handles all
centered, balanced normal multipliers simultaneously. The multiplier may
depend on f. Normals of zero support require only the weaker lower bound. -/
theorem sharp (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (he : 0<ε) :
    ∀ᶠ f in near 2 s, ∀ z ∈ BP.K s f (T s v),
    let K := H s u v f z v
    let B := H s u v f z u
    ∀ (e : E ≃L[ℝ] Space 2), MeasurePreserving e volume volume →
    ∃ M : Data base, M.surface e K ∧
    ∀ β p g k, 0 ≤ p → 0 < p+g → AEStronglyMeasurable (β : Index → ℝ) base →
    (∀ᵐ ω ∂base, β ω ∈ Icc (-g) p) → M.balanced β →
    (∫ ω, β ω*M.obs (e ⁻¹' K) ω ∂base) = 0 →
    (∀ᵐ ω ∂base, 0 < M.obs (e ⁻¹' K) ω → -k ≤ β ω) →
    |∫ ω, β ω*M.obs (e ⁻¹' B) ω ∂base| /
      (2*(Real.sqrt (V.errorV s f)*LH.span s u v f)) ≤
      min p (Real.sqrt (g*k)) + ε*(p+g)+p*ε := by
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,
    finite (μ:=base) hs h he,LH.finite hs h he] with f hf hk hq ht
  intro z hz K B e hm
  have hbody (y : ℝ) (hy : 0<y) : LH.Body (H s u v f z y) :=
    LH.body (HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z (MT.T_mem s hy))
  have hK : LH.Body K := hbody v (h.lo.trans h.hi)
  have hB : LH.Body B := hbody u h.lo
  have hv : volume.real K=1 := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  have hz' : (0:Space 2)∈K := by
    simpa only [K,H,HG.body,mem_setOf_eq,smul_zero,add_zero] using hz
  obtain ⟨M,hM⟩ := surface_exists hm hK
  refine ⟨M,hM,?_⟩
  intro β p g k hp hr ha hb hbal hmean hc
  have hw := Data.weighted ha hb
  have hw' : ∀ᵐ ω ∂base, 0 < M.obs (e ⁻¹' K) ω → p-β ω ≤ p+k :=
    hc.mono (fun ω ho hy => by linarith only [ho hy])
  obtain ⟨P,hP,hp',hs'⟩ := hq z hz' e hm M hM _ p g k hr hw
    (M.twist_balance hw hbal hM.1) (M.zero_mean hK hv hM hw hmean) hw'
  have hd : 0 < Real.sqrt (V.errorV s f)*LH.span s u v f :=
    mul_pos (Real.sqrt_pos.mpr hf.2) (sub_pos.mpr (LA.w_strict hk.2.1 h.lo h.hi))
  have hh := ht z K 1 hK zero_le_one (self_summand hK)
  change LH.score s u v f z K ≤ LH.length K K + ε*1 at hh
  rw [self_length hK hv,zero_add,mul_one] at hh
  exact signed_bound hd hp M hK hB hM hw hp' hmean hh hs'

end Planar.LP
