import PXPair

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


/-- Exact two-normal criterion for saturation of the signed dual
observation. The scalar equation tests only the two opposite unit
covectors perpendicular to the parallel edges. The geometry is read
from the width and the two endpoint sections. -/
theorem two_normals_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X U) (hx : x∈X)
    (hq : LB.QData s B L) (ha : LX.Peak B L c)
    (hun : ∀ t, LX.Peak B L t → t=c) (hd : |q|=1) :
    Saturated s u v X x U B L c q ↔
      ∃ (e : KG.E ≃L[ℝ] Space 2) (S : KG.Profile (e ⁻¹' X)),
        MeasurePreserving e volume volume ∧ (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧
        Eligible S (e.symm x).1 (2*B c / S.width) (B c) (B (-c)) (L (-c)) ∧
        2*q*(U (OC.form e (1,0))+U (OC.form e (-1,0))) = OC.width s u v*S.width := by
  have hs' : 0<1+2*s := by norm_num at hs;exact hs
  have hX := ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  have hD : 0<OC.width s u v := sub_pos.mpr (LA.w_strict (s:=s) le_rfl hr.lo hr.hi)
  have hopt := (OK.at_peak hs' (OK.left hs') hq ha).2.1
  obtain ⟨hk,hkp,hR,hb⟩ := peak_data hs' hq ha
  constructor
  · rintro ⟨e₀,M,w,t,ht',he₀,hsurf,hw,hbal,hm,hc,hend⟩
    obtain ⟨heq,P,J,hJ,_,hp,_,⟨a,b,hn,hseg⟩,_⟩ :=
      (PH.rigidity hs hr ht hx he₀ hsurf hq ha hun ht' hw hbal hm hc hd).mp hend
    subst t P
    obtain ⟨e,he,hN,he',S,h,hl⟩ := classify hs' hq ha hX hv hx hJ rfl hn hsurf hw hp hc
    have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
    have heq' : 2*B c / S.width = ‖b-a‖ :=
      (div_eq_iff S.pos.ne').mpr (by rw [mul_comm ‖b-a‖];exact h.dist.symm)
    refine ⟨e,S,he,hN,heq'.symm ▸ eligible_of_located h hl,?_⟩
    have hlim := tendsto_nhds_unique (OC.limit_view hs hr ht hJ.left) (OC.converges hs hr ht hw hp)
    rw [← hlim,pair_response hs hr ht he he' hn' hJ.left h hR,hopt] at hend
    exact (wall_equation hD hn' h.dist).mp hend
  rintro ⟨e,S,he,_,h,heq⟩
  let d := 2*B c / S.width
  have hd' : 0<d := div_pos (mul_pos (by norm_num) (hk.trans hkp)) S.pos
  have hv' : volume.real (e ⁻¹' X) = 1 :=
    (congrArg ENNReal.toReal (he.measure_preimage hX.compact.measurableSet.nullMeasurableSet)).trans hv
  have hpar := ((eligible_iff hv' hd' hk hkp hR hb).mp h).1
  have he' : e (0,d) = e (0,d)-0 := (sub_zero _).symm
  obtain ⟨J,f,M,w,hJ,hf,hsurf,hw,hbal,hp,hm,hc⟩ := certify hs' hq ha hX hv hx he he' hd' h
  refine ⟨f,M,w,c,ha.1,hf,hsurf,hw,hbal,hm,hc,?_⟩
  have hlim := tendsto_nhds_unique (OC.limit_view hs hr ht hJ.left) (OC.converges hs hr ht hw hp)
  rw [← hlim,pair_response hs hr ht he he' hd' hJ.left hpar hR,hopt]
  exact (wall_equation hD hd' hpar.dist).mpr heq

end Planar.PX
