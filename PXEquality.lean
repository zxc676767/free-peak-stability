import PXExact

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

open NP NJ ND JS
variable {x : Space 2} {u v q : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2} {U : Dual 2 → ℝ}

/-- Existence of a saturated signed surface observation for a limiting
response. Only the dual observation is optimized here. -/
def Saturated (s u v : ℝ) (X : Set (Space 2)) (x : Space 2) (U : Dual 2 → ℝ)
    (B L : ℝ → ℝ) (c q : ℝ) :=
  ∃ (e : KG.E ≃L[ℝ] Space 2) (M : LP.Data LP.base) (w : Index → ℝ) (t : ℝ),
    t ∈ Ioo (-1:ℝ) 1 ∧ MeasurePreserving e volume volume ∧ M.surface e (NJ.center X x) ∧
    Weight LP.base w (B t+L (-t)) ∧ M.balanced w ∧
    (∫ ω, w ω*M.obs (e ⁻¹' NJ.center X x) ω ∂LP.base) = 2*B t ∧
    (∀ᵐ ω ∂LP.base, 0<M.obs (e ⁻¹' NJ.center X x) ω → w ω ≤ B t+B (-t)) ∧
    q*((∫ ω, OC.act M e w U ω ∂LP.base) / OC.width s u v) = FG.objective B L c

/-- A characterization with no unknown surface measure, multiplier,
or complementary summand. The response identity is still essential. -/
theorem saturation_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X U) (hx : x∈X)
    (hq : LB.QData s B L) (ha : LX.Peak B L c)
    (hun : ∀ t, LX.Peak B L t → t=c) (hd : |q|=1) :
    Saturated s u v X x U B L c q ↔
      ∃ (a b : Space 2) (e : KG.E ≃L[ℝ] Space 2) (S : KG.Profile (e ⁻¹' X)),
        a≠b ∧ 0∈segment ℝ a b ∧ MeasurePreserving e volume volume ∧
        (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧ e (0,‖b-a‖)=b-a ∧
        Eligible S (e.symm x).1 ‖b-a‖ (B c) (B (-c)) (L (-c)) ∧
        ∀ Q, LX.Part X Q → q*OC.response s u v U Q =
          LX.cross X (segment ℝ a b) Q / FG.objective B L c := by
  have hs' : 0<1+2*s := by norm_num at hs;exact hs
  have hX := ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  constructor
  · rintro ⟨e,M,w,t,ht',he,hsurf,hw,hbal,hm,hc,hend⟩
    obtain ⟨heq,P,J,hJ,h₀,hp,_,⟨a,b,hn,hseg⟩,hQ⟩ :=
      (PH.rigidity hs hr ht hx he hsurf hq ha hun ht' hw hbal hm hc hd).mp hend
    subst t P
    obtain ⟨f,hf,hN,hf',S,h,hl⟩ := classify hs' hq ha hX hv hx hJ rfl hn hsurf hw hp hc
    exact ⟨a,b,f,S,hn,h₀,hf,hN,hf',eligible_of_located h hl,hQ⟩
  rintro ⟨a,b,e,S,hn,h₀,he,_,he',h,hQ⟩
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  obtain ⟨J,f,M,w,hJ,hf,hsurf,hw,hbal,hp,hm,hc⟩ := certify hs' hq ha hX hv hx he he' hn' h
  have hz : volume.real (segment ℝ a b)=0 := by
    have hz' : volume.real (e ⁻¹' move a (segment ℝ a b)) =
        volume.real (move a (segment ℝ a b)) := congrArg ENNReal.toReal
      (he.measure_preimage (move_body hJ.left a).compact.measurableSet.nullMeasurableSet)
    rwa [vertical_pre hn' he',vertical_vol,move_vol,eq_comm] at hz'
  exact ⟨f,M,w,c,ha.1,hf,hsurf,hw,hbal,hm,hc,
    (PH.rigidity hs hr ht hx hf hsurf hq ha hun ha.1 hw hbal hm hc hd).mpr
      ⟨rfl,_,_,hJ,h₀,hp,hz,⟨a,b,hn,rfl⟩,hQ⟩⟩

end Planar.PX
