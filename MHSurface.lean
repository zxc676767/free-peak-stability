import LXSurface

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB LP BP Ref KG
attribute [local instance] LB.unit_prob
variable {K P J Q D A B : Set (Space 2)}
  {s u v a c : ℝ} {U W : ℝ → ℝ}

/-- The signed pairing is retained by the summand representation, with
the same two compact convex summands for every observation body. -/
theorem surface_pairing (hs : 0<1+2*s) (hu : QData s U W)
    (hK : LH.Body K) (hv : volume.real K=1) (hz : (0:Space 2)∈K)
    {e : KG.E ≃L[ℝ] Space 2} (he : MeasurePreserving e volume volume)
    {M : LP.Data LP.base} (hM : M.surface e K) (hc : c∈Ioo (-1:ℝ) 1)
    {β : LP.Index → ℝ} (ha : AEStronglyMeasurable β LP.base)
    (hb : ∀ᵐ ω ∂LP.base, β ω ∈ Icc (-W (-c)) (U c)) (hbal : M.balanced β)
    (hmean : (∫ ω, β ω*M.obs (e ⁻¹' K) ω ∂LP.base) = 0)
    (hcontact : ∀ᵐ ω ∂LP.base, 0 < M.obs (e ⁻¹' K) ω → -U (-c) ≤ β ω) :
    ∃ P J, Test K P J U W c ∧ 0∈P ∧ 0∈J ∧ ∀ B, LH.Body B →
      (∫ ω, β ω*M.obs (e ⁻¹' B) ω ∂LP.base)/2 =
        U c*(mixed B K-mixed K K)-(mixed B P-mixed K P) := by
  letI := ν_prob hs
  obtain ⟨⟨_,hU⟩,⟨_,hW⟩⟩ := hu
  have hd : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have hpos := add_pos (HP.quantile_pos hU hc) (HP.quantile_pos hW hd)
  have hw := LP.Data.weighted ha hb
  have hw' : ∀ᵐ ω ∂LP.base, 0 < M.obs (e ⁻¹' K) ω → U c-β ω ≤ U c+U (-c) :=
    hcontact.mono (fun ω ho hy => by linarith only [ho hy])
  obtain ⟨P,J,hP,hJ,hp,hj,ht,hm,hsp,hcost⟩ :=
    M.dual hK hv hz he hM hpos hw (M.twist_balance hw hbal hM.1)
      (M.zero_mean hK hv hM hw hmean) hw'
  refine ⟨P,J,⟨hc,hP,hJ,hm,hsp,hcost⟩,hp,hj,?_⟩
  intro B hB
  rw [M.pairing hB hM hw ht,LH.diagonal hK,hv,hm]
  ring

/-- For the actual normalized secant levels every surface used in
surface_bound already supplies a signed test, before taking any limit. -/
theorem surface_test (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W) :
    ∀ᶠ f in near 2 s, ∀ z ∈ BP.K s f (Ref.T s v),
    let K := H s u v f z v
    let B := H s u v f z u
    ∀ (e : KG.E ≃L[ℝ] Space 2), MeasurePreserving e volume volume →
    ∀ M : LP.Data LP.base, M.surface e K →
    ∀ c∈Ioo (-1:ℝ) 1, ∀ β, AEStronglyMeasurable (β : LP.Index → ℝ) LP.base →
    (∀ᵐ ω ∂LP.base, β ω ∈ Icc (-W (-c)) (U c)) → M.balanced β →
    (∫ ω, β ω*M.obs (e ⁻¹' K) ω ∂LP.base) = 0 →
    (∀ᵐ ω ∂LP.base, 0 < M.obs (e ⁻¹' K) ω → -U (-c) ≤ β ω) →
    ∃ P J, Test K P J U W c ∧ 0∈P ∧ 0∈J ∧
      (∫ ω, β ω*M.obs (e ⁻¹' B) ω ∂LP.base)/2 =
        U c*(mixed B K-mixed K K)-(mixed B P-mixed K P) := by
  filter_upwards [near_data 2 s,near_cross (by decide) (by norm_num;exact hs) h] with f hf hk
  intro z hz K B e he M hM c hc β ha hb hbal hmean hcontact
  have hbody (y : ℝ) (hy : 0<y) : LH.Body (H s u v f z y) :=
    LH.body (HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z (MT.T_mem s hy))
  have hK : LH.Body K := hbody v (h.lo.trans h.hi)
  have hv : volume.real K=1 := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  have hz' : (0:Space 2)∈K := by
    simpa only [K,H,HG.body,mem_setOf_eq,smul_zero,add_zero] using hz
  obtain ⟨P,J,ht,hp,hj,hpair⟩ :=
    surface_pairing hs hu hK hv hz' he hM hc ha hb hbal hmean hcontact
  exact ⟨P,J,ht,hp,hj,hpair B (hbody u h.lo)⟩

end Planar.LX
