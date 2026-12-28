import PZCertificate
import PZLimit
import PWEquality
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PZ
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

theorem fitted_iff (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a) :
    sInf (PE.scores hk hz s u v U x) = OK.sharp s B L a ↔
    ∃ l₀ : JD.Test Z, PK.Polar s (prof hk hz) x l₀ ∧
      Certificate s u v (prof hk hz) X x U B L a l₀ := by
  have hs' : 0<1+2*s := by push_cast at hs;exact hs
  constructor
  · intro hscores
    obtain ⟨l₀,hp,he⟩ := PK.duality hs h hl hk hz x
    refine ⟨l₀,hp,(certificate_iff hs h hl hk hz hx hq ha hun hp).mp ?_⟩
    rw [hscores,OK.sharp,PK.value_eq hs h hl hk hz] at he
    exact mul_left_cancel₀ (by positivity : (1+2*s)/2≠0) he.symm
  rintro ⟨l₀,hp,hc⟩
  have he := (certificate_iff hs h hl hk hz hx hq ha hun hp).mpr hc
  apply le_antisymm (fitted_bound hs h hl hk hz hx hq ha)
  rw [PI.scores_eq hs h hl,OK.sharp,←he,←PK.value_eq hs h hl hk hz]
  apply le_csInf
  · exact ⟨_,_,_,0,PK.zero _ _ _,rfl⟩
  rintro _ ⟨_,_,ξ,hb,rfl⟩
  exact PK.weak hs hl.2.2.2.2.2.2.2.2.1 hp hb ξ

theorem saturated (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a)
    (ht : Tendsto (foot s u v F o w z) atTop (𝓝 x)) (hm : FlatMid s u v F m o)
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a))) :
    ∃ l₀ : JD.Test Z, PK.Polar s (prof hk hz) x l₀ ∧
      Certificate s u v (prof hk hz) X x U B L a l₀ := by
  apply (fitted_iff hs h hl hk hz hx hq ha hun).mp
  have hu := ((PE.trials hs h hl hk hz ht hm).best hl).2.2
  apply le_antisymm (fitted_bound hs h hl hk hz hx hq ha)
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨j,h₁,h₂⟩ := ((hu b hb).and (he.eventually_const_lt hb')).exists
  exact lt_asymm h₁ h₂
end Planar.PZ
