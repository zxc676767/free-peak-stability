import PSResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PV
open Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v t c : ℝ} {B L : ℝ → ℝ}
  {U : Dual 2 → ℝ} {x : Space 2} {l : JD.Test PI.Z}

/-- Contract the unit-ball representative of the dual functional. -/
def contract (l : JD.Test PI.Z) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : JD.Test PI.Z where
  f z := t*l.f z
  meas := measurable_const.mul l.meas
  bd z := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 (l.bd z)).trans ht.2

theorem polar (hp : PK.Polar s K x l) (ht : t∈Icc (0:ℝ) 1) :
    PK.Polar s K x (contract l ht) := by
  intro b r ha ξ
  have hi := mul_nonpos_of_nonneg_of_nonpos ht.1 (hp b r ha ξ)
  rw [PK.pair,← integral_const_mul] at hi
  simp only [PK.pair,contract,mul_assoc]
  simpa only [mul_assoc] using hi

theorem alpha (s : ℝ) (l : JD.Test PI.Z) (ht : t∈Icc (0:ℝ) 1) (ω : Dir 2) :
    PK.α s (contract l ht) ω=t*PK.α s l ω := by
  simp only [PK.α,JD.Product.alpha,contract,integral_const_mul]

theorem pivot (s : ℝ) (K : Profile₂) (x : Space 2) (l : JD.Test PI.Z)
    (ht : t∈Icc (0:ℝ) 1) :
    PK.pivot s K x (contract l ht)=t*PK.pivot s K x l := by
  simp only [PK.pivot,alpha,mul_assoc,integral_const_mul,mul_div_assoc]

theorem value (s u v : ℝ) (K : Profile₂) (U : Dual 2 → ℝ) (l : JD.Test PI.Z)
    (ht : t∈Icc (0:ℝ) 1) :
    PG.value s u v K U (PK.α s (contract l ht))=t*PG.value s u v K U (PK.α s l) := by
  simp only [PG.value,alpha,mul_assoc,integral_const_mul,mul_div_assoc]

theorem pivot_interior (hs : 0<1+((2:ℕ):ℝ)*s) (hv : volume.real K.body=1)
    (hx : x∈K.body) (l : JD.Test PI.Z) (ht : t∈Ioo (0:ℝ) 1) :
    PK.pivot s K x (contract l (Ioo_subset_Icc_self ht))∈Ioo (-1:ℝ) 1 := by
  rw [pivot,mem_Ioo,← abs_lt,abs_mul,abs_of_pos ht.1]
  exact (mul_le_of_le_one_right ht.1.le (PS.pivot_bound hs hv hx l)).trans_lt ht.2

end Planar.PV
