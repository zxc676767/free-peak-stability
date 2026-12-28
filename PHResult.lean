import PHQuantile
import LPBound

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PH
open Dimension NP NJ LP KL.Plane ND JS
variable {K X₀ P J : Set (Space 2)} {e : KG.E ≃L[ℝ] Space 2}
  {z : Space 2} {s u v p g k c a d : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ} {w : Ω → ℝ}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2}
  {U : Dual 2 → ℝ} {A L : ℝ → ℝ}

/-- Signed equality forces a segment test. The converse uses the response
on the whole cone of summands, with the same sign on all of them. -/
theorem rigidity (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hq : LB.QData s A L) (ha : LX.Peak A L a)
    (hun : ∀ t, LX.Peak A L t → t=a) (hmem : c ∈ Ioo (-1:ℝ) 1)
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c))
    (hd : |d|=1) :
    d*((∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v) = FG.objective A L a ↔
      c=a ∧ ∃ P J, LX.Test X₀ P J A L c ∧ 0 ∈ P ∧ M.test e w P ∧
        volume.real P=0 ∧ (∃ x y, x≠y ∧ P=segment ℝ x y) ∧
        ∀ Q, LX.Part X₀ Q → d*OC.response s u v U Q =
          LX.cross X₀ P Q / FG.objective A L a := by
  have hs' : 0 < 1+2*s := by norm_num at hs; exact hs
  constructor
  · intro htop
    obtain ⟨P,J,hPJ,h₀,hw',_,hres,_⟩ := test hs h ht hz he hsurf hq hmem hw hb hm hc
    rw [← hres] at htop
    obtain ⟨heq,hv,hQ⟩ := (OC.rigidity hs' h ht hq ha hun hPJ hd).mp htop
    obtain ⟨_,x,y,hxy,hP,_⟩ := OC.shape hs' h ht hq ha hun hPJ hd htop
    exact ⟨heq,P,J,hPJ,h₀,hw',hv,⟨x,y,hxy,hP⟩,hQ⟩
  rintro ⟨heq,P,J,hPJ,_,hw',hv,_,hQ⟩
  have hres := tendsto_nhds_unique (OC.limit_view hs h ht hPJ.left)
    (OC.converges hs h ht hw hw')
  rw [← hres]
  exact (OC.rigidity hs' h ht hq ha hun hPJ hd).mpr ⟨heq,hv,hQ⟩

theorem mean_zero (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U)
    (hsurf : M.surface e (center X₀ z)) :
    (∫ ω, OC.angular M e U ω ∂μ) = 0 := by
  have hk := LH.body ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  have hw : Weight μ (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hm : M.test e (fun _ => 1) X₀ := by
    intro B hB
    simpa only [center_move,move_mixed,one_mul] using hsurf.2 B hB
  have hh := OC.bound hs h ht hk zero_le_one (self_summand hk)
  have hres := tendsto_nhds_unique (OC.limit_view hs h ht hk)
    (OC.converges hs h ht hw hm)
  rw [self_length hk hv,hres,abs_nonpos_iff] at hh
  have hp : 0 < OC.width s u v := sub_pos.mpr (LA.w_strict (s:=s) le_rfl h.lo h.hi)
  rw [div_eq_zero_iff] at hh
  simpa only [OC.act,one_mul] using hh.resolve_right hp.ne'

end Planar.PH
