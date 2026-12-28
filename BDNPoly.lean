import BDNHull
import ONProject
import NICover
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

/-- The lifted scalar coordinate is the weight of the new point.
At weight one boundedness of the original polytope eliminates recession directions. -/
theorem poly (ha : PR.Solid A) (h₀ : 0∈A) (hA : ON.Polytope A) (p : Space n) :
    ON.Polytope (IAC.adjoin A p) := by
  obtain ⟨ι,hι,L,h,rfl⟩ := hA
  let M : ι ⊕ Bool → Dual n := Sum.elim L (fun _ => 0)
  let H : ι ⊕ Bool → ℝ := Sum.elim h (fun b => if b then 1 else 0)
  let D : ι ⊕ Bool → ℝ := Sum.elim (fun i => L i p-h i) (fun b => if b then -1 else 1)
  have he : IAC.adjoin (NI.cell L h) p =
      ON.projection M H (fun i (_ : Unit) => D i) {()} := by
    ext x
    rw [member ha]
    simp only [ON.projection,mem_setOf_eq,Finset.sum_singleton]
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      refine ⟨fun _ => t,?_⟩
      rintro (i|(_|_))
      · change L i ((1-t) • y+t • p)≤h i+(L i p-h i)*t
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (hy i) (sub_nonneg.mpr ht.2)]
      · simpa [M,H,D] using ht.1
      · simp [M,H,D];linarith only [ht.2]
    rintro ⟨w,hw⟩
    let t := w ()
    have ht : t∈Icc (0:ℝ) 1 := by
      constructor
      · simpa [t,M,H,D] using hw (.inr false)
      · have h₁ := hw (.inr true)
        simp [M,H,D] at h₁
        unfold t;linarith only [h₁]
    have hu (i) : L i (x-t • p) ≤ (1-t)*h i := by
      rw [map_sub,map_smul,smul_eq_mul]
      have h' : L i x ≤ h i+(L i p-h i)*t := hw (.inl i)
      linarith only [h']
    rcases ht.2.eq_or_lt with he|he
    · have hh (i) : 0≤h i := by simpa using h₀ i
      have hx : x-t • p=0 := by
        by_contra hn
        obtain ⟨i,hi⟩ := NI.positive_row ha.compact hh hn
        exact not_lt_of_ge ((hu i).trans_eq (by rw [he,sub_self,zero_mul])) hi
      refine ⟨0,h₀,t,ht,?_⟩
      rw [smul_zero,zero_add]
      exact (sub_eq_zero.mp hx).symm
    have ht' := sub_pos.mpr he
    refine ⟨(1-t)⁻¹ • (x-t • p),?_,t,ht,?_⟩
    · intro i
      rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ ht']
      exact hu i
    rw [smul_inv_smul₀ ht'.ne',sub_add_cancel]
  rw [he]
  exact ON.eliminate _ _ _ _

end Planar.BDN
