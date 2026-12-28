import PZSharp
import PWLimit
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

theorem limit (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    Tendsto (fun ε => FP.modulus 2 s ε / Real.sqrt ε) (𝓝[>] (0:ℝ))
      (𝓝 (OK.sharp s B L a)) := by
  obtain ⟨u,v,h⟩ := roots_exist (by decide) hs
  exact PW.limit hs hq ha (sequential hs h hq ha)

theorem match_all (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    let C := OK.sharp s B L a
    (NC.floor 2 s u v=C ∧ NC.ceiling 2 s u v=C) ∧
    Tendsto (NC.normalized (FP.modulus 2 s)) (𝓝[>] (0:ℝ)) (𝓝 C) ∧
    Tendsto (NC.normalized (NC.geometric 2 s u v)) (𝓝[>] (0:ℝ)) (𝓝 C) ∧
    Tendsto (NC.normalized (NS.game 2 s)) (𝓝[>] (0:ℝ)) (𝓝 C) ∧
    Tendsto (NC.normalized (OK.trapModulus s)) (𝓝[>] (0:ℝ)) (𝓝 C) :=
  ⟨PW.matching hs hq ha (sequential hs h hq ha) h,
    PW.common_limit hs hq ha (sequential hs h hq ha) h⟩

theorem planar (s : ℝ) (hs : 0<1+2*s) :
    ∃ B L a, LB.QData s B L ∧ LX.Peak B L a ∧ (∀ c, LX.Peak B L c → c=a) ∧
      0<OK.sharp s B L a ∧
      Tendsto (fun ε => FP.modulus 2 s ε/Real.sqrt ε) (𝓝[>] (0:ℝ))
        (𝓝 ((1+2*s)/2*min (B a) (Real.sqrt (B (-a)*L (-a))))) ∧
      ∀ u v, Roots 2 s u v →
        NC.floor 2 s u v=OK.sharp s B L a ∧ NC.ceiling 2 s u v=OK.sharp s B L a := by
  obtain ⟨B,L,hq,a,ha,hu⟩ := LB.QData_exists hs
  have ht : 0<1+((2:ℕ):ℝ)*s := by simpa using hs
  exact ⟨B,L,a,hq,ha,hu,OK.positive hs ha,limit ht hq ha,fun _ _ h => (match_all ht h hq ha).1⟩
end Planar.PZ
