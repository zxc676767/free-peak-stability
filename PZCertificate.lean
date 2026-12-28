import PZSharp
import PVResult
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

def Certificate (s u v : ℝ) (K : Profile₂) (X : Set (Space 2)) (x : Space 2)
    (U : Dual 2 → ℝ) (B L : ℝ → ℝ) (a : ℝ) (l₀ : JD.Test Z) : Prop :=
  pivot s K x l₀=a ∧ ∃ P J, LX.Test X P J B L a ∧ 0 ∈ P ∧
    PG.Represents K (PM.average K (centered s K x l₀)) (B a) P ∧
    volume.real P=0 ∧ (∃ x y, x≠y ∧ P=segment ℝ x y) ∧
    ∀ Q, LX.Part X Q → -OC.response s u v U Q = LX.cross X P Q / FG.objective B L a

theorem certificate_iff (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a) (hp : PK.Polar s (prof hk hz) x l₀) :
    PG.value s u v (prof hk hz) U (PK.α s l₀)=FG.objective B L a ↔
      Certificate s u v (prof hk hz) X x U B L a l₀ := by
  let K := prof hk hz
  let c := pivot s K x l₀
  have hv := PS.unit_vol hl hk hz
  by_cases hc : c∈Ioo (-1:ℝ) 1
  · have he := PG.rigidity hs h hl (show z+x∈X from hx) hq ha hun hc
      (pressure hs hl hk hz hx hq hp hc) (d:=1) (abs_one)
    rw [PS.value_eq hs h hl hk hz hx l₀,one_mul] at he
    simp only [neg_mul,one_mul] at he
    rw [he]
    constructor <;> rintro ⟨he,hj⟩ <;> subst a <;> exact ⟨rfl,hj⟩
  have hb := abs_le.mp (PS.pivot_bound hs hv hx l₀)
  have ht : c= -1 ∨ c=1 := by
    change ¬(-1<c ∧ c<1) at hc
    change -1≤c ∧ c≤1 at hb
    rcases hb.1.eq_or_lt with he|he
    · exact Or.inl he.symm
    exact Or.inr (le_antisymm hb.2 (le_of_not_gt fun hh => hc ⟨he,hh⟩))
  have he := PV.endpoint (u:=u) (v:=v) (U:=U) hs hv hx hq
    (fun _ h₁ h₂ => interior_bound hs h hl hk hz hx hq h₁ h₂) hp ht
  constructor
  · intro h₁
    exact (ha.2.1.ne (he.symm.trans h₁)).elim
  intro h₁
  have he' : c=a := h₁.1
  exact (hc (he'.symm ▸ ha.1)).elim
end Planar.PZ
