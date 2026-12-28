import LHExtract
import LHFinite
import LCResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

def cross (K P Q : Set (Space 2)) := mixed K P*mixed K Q-mixed P Q

def Part (K Q : Set (Space 2)) :=
  Body Q ∧ ∃ D, ∃ T : ℝ, Body D ∧ 0≤T ∧ Q+D=T • K

theorem Part.test (h : Part K P) (hk : Body K) :
    ∃ R≥0, Summand K P R := by
  obtain ⟨hP,J,R,hJ,hR,he⟩ := h
  exact ⟨R,hR,summand_of_eq hk hP hJ hR he⟩

theorem m_add (ha : Body A) (hp : Body P) (hq : Body Q) :
    mixed A (P+Q)=mixed A P+mixed A Q := by
  rw [LH.symm,LH.add hp hq ha,LH.symm P,LH.symm Q]

theorem m_scale (ha : Body A) (hq : Body Q) (ht : 0≤t) :
    mixed A (t • Q)=t*mixed A Q := by
  rw [LH.symm,LH.smul hq ha ht,LH.symm Q]

theorem test_sum (hk : Body K) (hp : Part K P) (hq : Part K Q) (ht : 0≤t) :
    ∃ R≥0, Summand K (P+t • Q) R := by
  obtain ⟨R,hR,J,hJ,hj⟩ := hp.test hk
  obtain ⟨T,hT,D,hD,hd⟩ := hq.test hk
  refine ⟨R+t*T,by positivity,J+t • D,hJ.add (hD.smul _),?_⟩
  intro A ha
  rw [m_add (body ha) hp.1 (hq.1.smul _),m_scale (body ha) hq.1 ht,
      m_add (body ha) hJ (hD.smul _),m_scale (body ha) hD ht]
  linarith only [hj A ha,congrArg (fun x => t*x) (hd A ha)]

theorem length_sq (hk : Body K) (hv : volume.real K=1) (hp : Body P) :
    length K P ^ 2 = (mixed K P)^2-volume.real P := by
  have hn := mixed_sq hk hp
  rw [hv,one_mul] at hn
  exact Real.sq_sqrt hn

theorem expand (hk : Body K) (hv : volume.real K=1) (hp : Body P)
    (hq : Body Q) (ht : 0≤t) :
    length K (P+t • Q)^2 = length K P^2+2*t*cross K P Q+t^2*length K Q^2 := by
  rw [length_sq hk hv (hp.add (hq.smul _)),length_sq hk hv hp,length_sq hk hv hq,
    m_add hk hp (hq.smul _),m_scale hk hq ht,← diagonal (hp.add (hq.smul _)),
    LH.add hp (hq.smul _) (hp.add (hq.smul _)),LH.smul hq (hp.add (hq.smul _)) ht,
    m_add hp hp (hq.smul _),m_add hq hp (hq.smul _),m_scale hp hq ht,m_scale hq hq ht,
    diagonal hp,diagonal hq,LH.symm Q P]
  unfold cross
  ring

end Planar.LX
