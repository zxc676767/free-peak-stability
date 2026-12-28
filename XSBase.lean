import XRMeas
import OKPress
import NLResult
import LCDist
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

def pull (A : Set KG.E) := splitE ⁻¹' A

theorem compact_pull (h : IsCompact A) : IsCompact (pull A) := by
  have he : pull A = (fun q : KG.E => Patch.point q.1 q.2) '' A := by
    change splitE ⁻¹' A = _
    have h₀ : splitE ⁻¹' A = splitE.symm '' A := by
      ext x
      constructor
      · exact fun hx => ⟨splitE x,hx,splitE.symm_apply_apply x⟩
      rintro ⟨q,hq,rfl⟩
      simpa using hq
    rw [h₀]
    exact congrArg (fun f : KG.E → E => f '' A) (funext fun q => Patch.split_inv q.1 q.2)
  rw [he]
  exact h.image (by fun_prop)

theorem vol_pull (h : IsCompact A) : volume.real (pull A) = volume.real A :=
  congrArg ENNReal.toReal (split_mp.measure_preimage h.measurableSet.nullMeasurableSet)

theorem solid (S : KG.Profile A) (hv : volume.real A=1) : Solid (pull A) := by
  refine ⟨compact_pull S.compact,?_,by rw [vol_pull S.compact,hv];exact zero_lt_one⟩
  intro x hx y hy a b ha hb he
  exact S.convex (show splitE x∈A from hx) (show splitE y∈A from hy) ha hb he

theorem dilation (A : Set KG.E) (t : ℝ) : pull (t • A) = shell (pull A) 0 t := by
  ext x
  constructor
  · rintro ⟨q,hq,he⟩
    refine ⟨splitE.symm q,show splitE (splitE.symm q)∈A by simpa using hq,?_⟩
    simp only [zero_add]
    apply splitE.injective
    change t • splitE (splitE.symm q) = splitE x
    simpa using he
  rintro ⟨q,hq,rfl⟩
  simp only [zero_add]
  exact ⟨splitE q,hq,rfl⟩

theorem mono_smul (S : KG.Profile A) (hz : 0∈A) (ht : 0≤t) (hu : t≤u) : t • A ⊆ u • A := by
  rw [show u=t+(u-t) by ring,S.convex.add_smul ht (sub_nonneg.mpr hu)]
  intro q hq
  exact ⟨q,hq,_,⟨0,hz,rfl⟩,by simp⟩

theorem scale_vertical (hp : 0<p) (γ : ℝ) :
    PX.vertical (p*γ) = p • PX.vertical γ := by
  ext q
  constructor
  · intro h
    obtain ⟨ha,hb,hc⟩ := PX.vertical_mem.mp h
    refine ⟨(0,q.2/p),PX.vertical_mem.mpr ⟨rfl,div_nonneg hb hp.le,?_⟩,?_⟩
    · exact (div_le_iff₀ hp).mpr ((mul_comm p γ) ▸ hc)
    exact Prod.ext (by simp [ha]) (by simp [mul_div_cancel₀ _ hp.ne'])
  rintro ⟨q,hq,rfl⟩
  obtain ⟨ha,hb,hc⟩ := PX.vertical_mem.mp hq
  exact PX.vertical_mem.mpr ⟨by simp [ha],mul_nonneg hp.le hb,mul_le_mul_of_nonneg_left hc hp.le⟩

theorem scale_layer (hp : 0<p) (γ t : ℝ) :
    (p*t) • A+PX.vertical (p*γ) = p • (t • A+PX.vertical γ) := by
  rw [scale_vertical hp,mul_smul]
  ext q
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,smul_add p a b⟩
  rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,(smul_add p a b).symm⟩

def body (A : Set KG.E) (γ t : ℝ) := {x : E | 0≤t ∧ splitE x∈t • A + PX.vertical γ}

theorem body_eq (A : Set KG.E) (γ : ℝ) (ht : 0≤t) :
    body A γ t = pull (t • A + PX.vertical γ) := by ext; simp [body,pull,ht]

theorem body_compact (h : IsCompact A) (γ t : ℝ) : IsCompact (body A γ t) := by
  by_cases ht : 0≤t
  · rw [body_eq A γ ht]
    exact compact_pull ((h.smul t).add (isCompact_singleton.prod isCompact_Icc))
  simp [body,ht]

end Planar.XS
