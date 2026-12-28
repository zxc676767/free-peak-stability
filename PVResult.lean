import PVScale
import PVContinuous
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PV
open Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v t c : ℝ} {B L : ℝ → ℝ}
  {U : Dual 2 → ℝ} {x : Space 2} {l : JD.Test PI.Z}

/-- Contraction tests the open range of the scalar parameter without
changing either linear functional except by the contraction ratio. -/
theorem extend (hs : 0<1+((2:ℕ):ℝ)*s) (hv : volume.real K.body=1)
    (hx : x∈K.body) (hq : LB.QData s B L)
    (hi : ∀ f : JD.Test PI.Z, PK.Polar s K x f → PK.pivot s K x f∈Ioo (-1:ℝ) 1 →
      |PG.value s u v K U (PK.α s f)| ≤ FG.objective B L (PK.pivot s K x f))
    (hp : PK.Polar s K x l) :
    |PG.value s u v K U (PK.α s l)| ≤ FG.objective B L (PK.pivot s K x l) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] (1:ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi' : ∀ᶠ t in 𝓝[<] (1:ℝ), t∈Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually_const_lt zero_lt_one] with t ht₁ ht₀
    exact ⟨ht₀,ht₁⟩
  have hc : PK.pivot s K x l ∈ Icc (-1:ℝ) 1 := abs_le.mp (PS.pivot_bound hs hv hx l)
  have hc' : Tendsto (fun t : ℝ => t*PK.pivot s K x l) (𝓝[<] (1:ℝ))
      (𝓝[Icc (-1:ℝ) 1] (PK.pivot s K x l)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [one_mul] using ht.mul_const (PK.pivot s K x l)
    filter_upwards [hi'] with t h
    have he := pivot_interior hs hv hx l h
    rw [pivot] at he
    exact Ioo_subset_Icc_self he
  have hu := (objective_cont hs hq _ hc).tendsto.comp hc'
  have hd := (ht.mul_const (PG.value s u v K U (PK.α s l))).abs
  rw [one_mul] at hd
  refine le_of_tendsto_of_tendsto hd hu ?_
  filter_upwards [hi'] with t ht'
  have he := hi _ (polar hp (Ioo_subset_Icc_self ht')) (pivot_interior hs hv hx l ht')
  rw [pivot,value] at he
  exact he

theorem endpoint (hs : 0<1+((2:ℕ):ℝ)*s) (hv : volume.real K.body=1)
    (hx : x∈K.body) (hq : LB.QData s B L)
    (hi : ∀ f : JD.Test PI.Z, PK.Polar s K x f → PK.pivot s K x f∈Ioo (-1:ℝ) 1 →
      |PG.value s u v K U (PK.α s f)| ≤ FG.objective B L (PK.pivot s K x f))
    (hp : PK.Polar s K x l) (he : PK.pivot s K x l= -1 ∨ PK.pivot s K x l=1) :
    PG.value s u v K U (PK.α s l)=0 := by
  have hh := extend hs hv hx hq hi hp
  rw [objective_end hs hq he] at hh
  exact abs_nonpos_iff.mp hh

end Planar.PV
