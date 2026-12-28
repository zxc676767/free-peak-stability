import OKUniformV
import OKReflect
import FSEnvelope


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {g : E → ℝ}

theorem Placed.identify (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    chooseγ s u (V.errorV s f) = γ := by
  have hv := vol_pos hu
  rw [hpl.gap hs hu hg,_root_.Planar.OK.gap,LB.exact_gap hs hu hg,chooseγ,HB.adjust,
    Real.sqrt_sq (by positivity)]
  norm_num
  have hd : 0 < 2+(1+2*s)*(γ/V₀ u) := by positivity
  rw [show 1-(1+2*s)*(γ/V₀ u/(2+(1+2*s)*(γ/V₀ u)))=2/(2+(1+2*s)*(γ/V₀ u)) by
    field_simp]
  field_simp
  ring

def oriented (u : ℝ) (v : E) := if v 0≤1/2 then u else u⁻¹

theorem Placed.reorient (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    0<oriented u v ∧ ∃ w g, w 0 ≤ (1:ℝ)/2 ∧
    Placed s (oriented u v) (chooseγ s (oriented u v) (V.errorV s f)) w g ∧ scoreA s g=scoreA s f := by
  unfold oriented
  split_ifs with h
  · rw [hpl.identify hs hu hg]
    exact ⟨hu,v,f,h,hpl,rfl⟩
  rw [← choose_inv hu,hpl.identify hs hu hg]
  exact ⟨inv_pos.mpr hu,reflectV u v,_,by
    change 1-v 0≤1/2;linarith only [h],hpl.reflect hu,score_affine hs _ _ hpl.law⟩

/-- Affine images of trapezoidal layers. The normalized vertex may
be anywhere in the closed base, including either of the vertical faces. -/
def Trapezoidal (s : ℝ) (g : E → ℝ) : Prop := ∃ u>0, ∃ γ≥0, ∃ v f,
  Placed s u γ v f ∧ ∃ (A : E ≃ₗ[ℝ] E) (z : E), g=JI.imageDensity A z f

theorem Trapezoidal.law (h : Trapezoidal s g) : Law s g := by
  obtain ⟨_,_,_,_,_,_,h,A,z,rfl⟩ := h
  exact JI.image_law A z h.law

theorem anchored (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    Placed s u γ 0 (lawFn s u γ) := by
  obtain ⟨hf,_,hl⟩ := normalized hs hu hg
  refine ⟨hf,LB.zero_mem u le_rfl zero_le_one,?_⟩
  intro y hy
  rw [hl y hy]
  ext x
  simp [moved_iff]

theorem trap_upper (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ g, Trapezoidal s g → V.errorV s g=ε → scoreA s g<r := by
  filter_upwards [uniform_upperV hs hq hp hr] with ε hε
  rintro g ⟨u,hu,γ,hg,v,f,hpl,A,z,rfl⟩ he
  have hh : V.errorV s f=ε := by
    rw [V.errorV,(JI.preserved A z hpl.law).2] at he
    exact he
  obtain ⟨h₀,w,h,hw,hph,he'⟩ := hpl.reorient hs hu hg
  rw [hh] at hph
  rw [score_affine hs A z hpl.law,← he']
  exact hε _ h₀ _ _ hph hw

theorem trap_necessary (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    {ι : Type*} {l : Filter ι} {U Γ : ι → ℝ} {W : ι → E} {G : ι → E → ℝ}
    (h : ∀ᶠ i in l, 0<U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (he : Tendsto (fun i => V.errorV s (G i)) l (𝓝[>] (0:ℝ)))
    (ht : Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c))) :
    Tendsto (fun i => oriented (U i) (W i)) l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.mpr ?_
  rintro K ⟨hk,hi⟩
  obtain ⟨r,hr,hg⟩ := uniform_gapV hs hq hp hk hi
  filter_upwards [he.eventually hg,ht.eventually_const_lt hr,h] with i hg hr h
  obtain ⟨hu,hγ,hpl⟩ := h
  obtain ⟨h₀,w,h,hw,hph,he'⟩ := hpl.reorient hs hu hγ
  exact Classical.byContradiction fun hn => lt_asymm hr ((he'.symm.trans_lt (hg _ h₀ hn _ _ hph hw)))

end Planar.OK
