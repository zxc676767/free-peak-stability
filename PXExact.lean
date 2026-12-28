import PXEligible
import PXBoundary
import PXTilt

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

/-- A surface certificate for a prescribed segment. No assumption on
an information law or its limiting first variation is made here. -/
def Certificate (X P : Set (Space 2)) (x : Space 2) (B L : ℝ → ℝ) (c : ℝ) :=
  ∃ (J : Set (Space 2)) (e : KG.E ≃L[ℝ] Space 2) (M : LP.Data LP.base) (w : Index → ℝ),
    LX.Test X P J B L c ∧ MeasurePreserving e volume volume ∧ M.surface e (NJ.center X x) ∧
    Weight LP.base w (B c+L (-c)) ∧ M.balanced w ∧ M.test e w P ∧
    (∫ ω, w ω*M.obs (e ⁻¹' NJ.center X x) ω ∂LP.base) = 2*B c ∧
    (∀ᵐ ω ∂LP.base, 0<M.obs (e ⁻¹' NJ.center X x) ω → w ω ≤ B c+B (-c))

theorem certify (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L c)
    (hX : PR.Solid X) (hv : volume.real X=1) (hx : x∈X)
    (he : MeasurePreserving e volume volume) (he' : e (0,d)=b-a) (hd : 0<d)
    {S : KG.Profile (e ⁻¹' X)}
    (h : Eligible S (e.symm x).1 d (B c) (B (-c)) (L (-c))) :
    Certificate X (segment ℝ a b) x B L c := by
  obtain ⟨hk,hkp,hR,hb⟩ := peak_data hs hq ha
  have hv' : volume.real (e ⁻¹' X) = 1 :=
    (congrArg ENNReal.toReal (he.measure_preimage hX.compact.measurableSet.nullMeasurableSet)).trans hv
  have hp : LH.Body (segment ℝ a b) := by
    refine ⟨?_,convex_segment _ _,⟨a,left_mem_segment ..⟩⟩
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨hpar,hloc⟩ := (eligible_iff hv' hd hk hkp hR hb).mp h
  have h₀ := LH.body hX
  have hsurf := carrier_surface S he h₀ x
  have hw := tilt_weight hpar hd hR
  have hbal := tilt_balanced hpar
  have ht := tilt_test hpar hd he he' hp
  have hm : mixed X (segment ℝ a b)=B c := by
    linarith only [width_eq hX he hd he' hp S,hpar.dist]
  obtain ⟨J,hJ⟩ := restore h₀ hv hp hm hR hb he hsurf hw hbal ht
  refine ⟨J,e,carrier S,tilt S d,hJ.test ha.1,he,?_,hw,hbal,ht,?_,?_⟩
  · rwa [PH.center_move]
  · rw [PH.center_move,← ht _ (move_body h₀ _),PH.move_left,hm]
  rw [PH.center_move]
  exact Eventually.of_forall (tilt_contact hx hloc (add_pos (hk.trans hkp) hk).le)

/-- Complete geometric equivalence at the surface-test level. A realizable
weighted test exists exactly when one orthonormal frame aligned with
the segment satisfies the two inequalities in Eligible. -/
theorem certificate_iff (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L c)
    (hX : PR.Solid X) (hv : volume.real X=1) (hx : x∈X) (hn : a≠b) :
    Certificate X (segment ℝ a b) x B L c ↔
    ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
      (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧ e (0,‖b-a‖) = b-a ∧
      ∃ S : KG.Profile (e ⁻¹' X), Eligible S (e.symm x).1 ‖b-a‖ (B c) (B (-c)) (L (-c)) := by
  constructor
  · rintro ⟨J,e₀,M,w,ht,_,hsurf,hw,_,hp,_,hc⟩
    obtain ⟨e,he,hN,he',S,h,hl⟩ := classify hs hq ha hX hv hx ht rfl hn hsurf hw hp hc
    exact ⟨e,he,hN,he',S,eligible_of_located h hl⟩
  rintro ⟨e,he,_,he',S,h⟩
  exact certify hs hq ha hX hv hx he he' (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)) h

end Planar.PX
