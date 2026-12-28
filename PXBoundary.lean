import PXCarrier
import PXResult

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

open Curve
variable {S : KG.Profile (e ⁻¹' X)}

theorem center_left (hx : x∈X) (h : (e.symm x).1 = S.left) :
    LP.left (e ⁻¹' move x X) = 0 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨0,?_,rfl⟩
    simpa using move_mem hx
  rintro _ ⟨u,⟨y,hy,he⟩,rfl⟩
  have hu : u=e.symm y-e.symm x := by
    rw [← map_sub,show y-x=e u from he,e.symm_apply_apply]
  rw [hu,Prod.fst_sub,h]
  exact sub_nonneg.mpr (S.support _ (show e.symm y ∈ e ⁻¹' X by simpa using hy)).1

theorem center_right (hx : x∈X) (h : (e.symm x).1 = S.left+S.width) :
    LP.right (e ⁻¹' move x X) = 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨0,?_,rfl⟩
    simpa using move_mem hx
  rintro _ ⟨u,⟨y,hy,he⟩,rfl⟩
  have hu : u=e.symm y-e.symm x := by
    rw [← map_sub,show y-x=e u from he,e.symm_apply_apply]
  rw [hu,Prod.fst_sub,h]
  exact sub_nonpos.mpr (S.support _ (show e.symm y ∈ e ⁻¹' X by simpa using hy)).2

theorem tilt_contact (hx : x∈X) (h : Located S (e.symm x).1 d p k g) (hh : 0≤p+k) :
    ∀ ω : Index, 0<(carrier S).obs (e ⁻¹' move x X) ω → tilt S d ω ≤ p+k := by
  rintro ⟨i,u⟩ hpos
  rcases h with ⟨he,h⟩|⟨he,h⟩
  · have ht := (div_le_iff₀ (h.1.trans h.2.1)).mpr h.2.2.2.1
    have hz := center_left hx he
    fin_cases i <;> simp +decide [tilt,hh,ht]
    simp +decide [carrier,surfaceData,graph,Data.obs,Chain.density,tag,bit,indicator,wall,hz]
      at hpos
  have ht := (div_le_iff₀ (h.1.trans h.2.1)).mpr h.2.2.2.1
  have hz := center_right hx he
  fin_cases i <;> simp +decide [tilt,hh,ht]
  simp +decide [carrier,surfaceData,graph,Data.obs,Chain.density,tag,bit,indicator,wall,hz]
    at hpos

end Planar.PX
