import LWIntersect

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

open HB

theorem weighted_pos (ha : 0<a) (ht : t∈Icc (0:ℝ) 1) : 0 < t+(1-t)*a := by
  rcases ht.1.eq_or_lt with e|h
  · simpa [← e] using ha
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr ht.2) ha.le)

theorem edges_pos (n : ℕ) (ha : 0<a) (hb : 0<b) (i : Fin (n+2)) : 0<edges n a b i := by
  cases i using Fin.cases
  · simpa [edges] using ha
  next i =>
    cases i using Fin.cases
    · simpa [edges] using hb
    simp [edges]

theorem edges_one (n : ℕ) (i : Fin (n+2)) : edges n 1 1 i = 1 := by
  cases i using Fin.cases
  · simp [edges]
  next i => cases i using Fin.cases <;> simp [edges]

theorem mix_eq (n : ℕ) (ha : 0<a) (hb : 0<b) (ht : t∈Icc (0:ℝ) 1) :
    JS.mix (box2 n 1 1) (box2 n a b) t = box2 n (t+(1-t)*a) (t+(1-t)*b) := by
  refine Subset.antisymm (mix_sub n a b ht) ?_
  intro p hp
  let d := edges n (t+(1-t)*a) (t+(1-t)*b)
  have hd : ∀ i, 0<d i := edges_pos n (weighted_pos ha ht) (weighted_pos hb ht)
  let x : Space (n+2) := (EuclideanSpace.equiv _ ℝ).symm (fun i => p i/d i)
  let y : Space (n+2) := (EuclideanSpace.equiv _ ℝ).symm (fun i => edges n a b i*x i)
  have hx (i : Fin (n+2)) : x i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hp i).1 (hd i).le,(div_le_one (hd i)).mpr (hp i).2⟩

  have hx' : x ∈ box2 n 1 1 := fun i => by rw [edges_one];exact hx i
  have hy : y ∈ box2 n a b := fun i =>
    ⟨mul_nonneg (edges_pos n ha hb i).le (hx i).1,
      mul_le_of_le_one_right (edges_pos n ha hb i).le (hx i).2⟩
  refine ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  ext i
  change t*x i+(1-t)*(edges n a b i*x i)=p i
  have he : t+(1-t)*edges n a b i=d i := by
    simpa only [edges_one,mul_one] using edge_mix n a b t i
  rw [← mul_assoc,← add_mul,he]
  exact mul_div_cancel₀ _ (hd i).ne'

theorem mix_exact (n : ℕ) (hb : 0<b) (ht : t∈Icc (0:ℝ) 1) :
    volume.real (JS.mix (box2 n 1 1) (box2 n b⁻¹ b) t)-1 =
      t*(1-t)*(1-b)^2/b := by
  rw [mix_eq n (inv_pos.mpr hb) hb ht,
    box_vol n (weighted_pos (inv_pos.mpr hb) ht) (weighted_pos hb ht)]
  field_simp
  ring

end Planar.LW
