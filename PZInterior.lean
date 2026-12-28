import PLTests
import PTSupport
import PTPrice
import PUResult
import PSResult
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

theorem pressure (hs : 0<1+((2:ℕ):ℝ)*s)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L)
    (hp : PK.Polar s (prof hk hz) x l₀)
    (hc : pivot s (prof hk hz) x l₀∈Ioo (-1:ℝ) 1) :
    let K := prof hk hz
    let c := pivot s K x l₀
    PG.Pressure K (center X (z+x)) (PM.average K (centered s K x l₀))
      (B c) (L (-c)) (B (-c)) := by
  intro K c
  have hv := PS.unit_vol hl hk hz
  have ht := PT.support_bounds hs hq hv hx hc (PL.upper hp hs) (PL.lower hp hs)
  have hu := PU.lower hs hq hc hv hx (PL.wall hp hs)
  have he := PT.price hs hq hc
  apply PS.pressure hs hl hk hz hx hp _ (ht.mono fun _ h => h.2)
  filter_upwards [ht,hu,PL.normal_one K,normal_ae K] with ω ht' hu' hn ha
  refine ⟨?_,ht'.1⟩
  by_cases hy : normal K ω x=1
  · exact hu' hy
  apply (neg_le_neg he).trans (ht'.2 _)
  rw [height_eq,hn]
  exact sub_pos.mpr (lt_of_le_of_ne (ha.1.1 x hx) hy)

theorem interior_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L)
    (hp : PK.Polar s (prof hk hz) x l₀)
    (hc : pivot s (prof hk hz) x l₀∈Ioo (-1:ℝ) 1) :
    |PG.value s u v (prof hk hz) U (PK.α s l₀)| ≤
      FG.objective B L (pivot s (prof hk hz) x l₀) := by
  have ht := pressure hs hl hk hz hx hq hp hc
  have hv : z+x∈X := hx
  rw [←PS.value_eq hs h hl hk hz hx l₀]
  unfold FG.objective
  rw [mul_comm (B (-_))]
  exact PG.bound hs h hl hv ht
end Planar.PZ
