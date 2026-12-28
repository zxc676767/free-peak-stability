import BCFBase

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCF
open Dimension ND NP NJ BAP
variable {n : ℕ} {ι : Type*} {r t : ℝ}

variable {K : Set (Space (n+1))} {l : ι → Dual (n+1)} {h : ι → ℝ}
  {a x : Space (n+1)} {q : ι → Space (n+1)} {i j : ι}
  {e : ι → NI.Chart n} {z : ι → ℝ}


theorem combine {y : Space (n+1)}
    (hx : ∀ j, j≠i → (h i-l i x)/(h i-l i a) ≤ (h j-l j x)/(h j-l j a) ∧ l j x ≤ h j)
    (hy : y∈zone l h a i) (ht : 0≤t) (hr : 0<r) (hs : t+r=1) :
    t • x + r • y ∈ zone l h a i := by
  have ha (j : ι) : (h j-l j (t • x+r • y))/(h j-l j a) =
      t*((h j-l j x)/(h j-l j a)) + r*((h j-l j y)/(h j-l j a)) := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      ←mul_div_assoc,←mul_div_assoc,←add_div]
    congr 1
    linear_combination -h j * hs
  intro j hj
  constructor
  · rw [ha,ha]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx j hj).1 ht)
      (mul_lt_mul_of_pos_left (hy j hj).1 hr)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx j hj).2 ht)
    (mul_lt_mul_of_pos_left (hy j hj).2 hr)).trans_eq ?_
  rw [←add_mul,hs,one_mul]

theorem zone_convex (l : ι → Dual (n+1)) (h : ι → ℝ) (a : Space (n+1)) (i : ι) :
    Convex ℝ (zone l h a i) := by
  intro x hx y hy t r ht hr hs
  rcases hr.eq_or_lt with he|he
  · rw [←he,add_zero] at hs
    rwa [hs,one_smul,←he,zero_smul,add_zero]
  exact combine (fun j hj => ⟨(hx j hj).1.le,(hx j hj).2.le⟩) hy ht he hs

/-- In particular, contact cells are preserved by every positive contraction
about the origin, even if the origin belongs to several facets. -/
theorem zone_contract (ha : ∀ i, l i a < h i) (hn : ∀ i, 0 ≤ h i)
    (hi : h i=0) (hx : x∈zone l h a i) (hr : r∈Ioc (0:ℝ) 1) :
    r • x ∈ zone l h a i := by
  have h₀ (j) (_ : j ≠ i) : (h i-l i 0)/(h i-l i a) ≤ (h j-l j 0)/(h j-l j a) ∧ l j 0 ≤ h j := by
    rw [map_zero,map_zero,sub_zero,sub_zero,hi,zero_div]
    exact ⟨div_nonneg (hn j) (sub_nonneg.mpr (ha j).le),hn j⟩
  simpa only [smul_zero,zero_add] using combine h₀ hx (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)

end Planar.BCF