import PZInterior
import PWUpper
import PVScale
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

theorem dual_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L)
    (ha : LX.Peak B L a) (hp : PK.Polar s (prof hk hz) x l₀) :
    |PG.value s u v (prof hk hz) U (PK.α s l₀)| ≤ FG.objective B L a := by
  by_contra! hh
  have hpos := ha.2.1.trans hh
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_one hpos).mpr hh)
  have ht₀ := (div_pos ha.2.1 hpos).trans ht
  have hmem := PV.pivot_interior hs (PS.unit_vol hl hk hz) hx l₀ (t:=t) ⟨ht₀,ht'⟩
  have hb := (interior_bound hs h hl hk hz hx hq
    (PV.polar hp (Ioo_subset_Icc_self (show t∈Ioo (0:ℝ) 1 from ⟨ht₀,ht'⟩))) hmem).trans
    (ha.2.2 (Ioo_subset_Icc_self hmem))
  rw [PV.value,abs_mul,abs_of_pos ht₀] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp ht)

theorem fitted_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L)
    (ha : LX.Peak B L a) :
    sInf (PE.scores hk hz s u v U x) ≤ OK.sharp s B L a := by
  obtain ⟨l₀,hp,he⟩ := PK.duality hs h hl hk hz x
  rw [he,PK.value_eq hs h hl hk hz,OK.sharp]
  have hs' : 0<1+2*s := by push_cast at hs;exact hs
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dual_bound hs h hl hk hz hx hq ha hp))
    (by positivity)

theorem sequential (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    PW.Sequential s (OK.sharp s B L a) := by
  intro F hf
  obtain ⟨k,m,o,w,X,U,hk,hl,_,hK,z,hz,x,hx,_,_,_,_,hu⟩ := PE.extract hs h hf
  refine ⟨k,hk,fun c hc => ?_⟩
  exact hu c ((fitted_bound hs h hl hK hz hx hq ha).trans_lt hc)
end Planar.PZ
