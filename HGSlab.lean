import HBBox

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {l r l' r' : Fin n → ℝ}

/-- Restricting one coordinate to a slab bounds the common volume, without any
assumption on alignment of the two boxes. -/
theorem slab (h : l ≤ r) (h' : l' ≤ r') (i : Fin n) :
    volume.real (rect l r ∩ rect l' r') * (r i-l i)
    ≤ volume.real (rect l r) * (r' i-l' i) := by
  let a := Function.update l i (l' i)
  let b := Function.update r i (r' i)
  have hab : a ≤ b := by
    intro j
    by_cases hj : j = i
    · simpa [a,b,hj] using h' i
    simpa [a,b,hj] using h j
  have hs : rect l r ∩ rect l' r' ⊆ rect a b := by
    intro x hx j
    by_cases hj : j = i
    · subst j;simpa [a,b] using hx.2 i
    simpa [a,b,hj] using hx.1 j
  apply le_trans (mul_le_mul_of_nonneg_right
    (measureReal_mono hs (rect_compact a b).measure_lt_top.ne) (sub_nonneg.mpr (h i)))
  rw [rect_vol hab,rect_vol h]
  have he : (∏ j ∈ Finset.univ.erase i, (b j-a j)) = ∏ j ∈ Finset.univ.erase i, (r j-l j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    simp only [a,b,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => b j-a j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => r j-l j) (Finset.mem_univ i),he]
  simp only [a,b,Function.update_self]
  exact (by apply le_of_eq; ring)

theorem rect_shell (z : Space n) (hd : 0<d) (l r : Fin n → ℝ) :
    BL.shell (rect l r) z d = rect (fun i => z i+d*l i) (fun i => z i+d*r i) := by
  ext x
  rw [shell_iff hd]
  constructor
  · intro hx i
    have h : d⁻¹*(x i-z i) ∈ Icc (l i) (r i) := hx i
    rw [← div_eq_inv_mul,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd] at h
    change z i+d*l i ≤ x i ∧ x i ≤ z i+d*r i
    exact ⟨by linarith! only [h.1],by linarith! only [h.2]⟩
  intro hx i
  change d⁻¹*(x i-z i) ∈ Icc (l i) (r i)
  rw [← div_eq_inv_mul,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
  have h : z i+d*l i ≤ x i ∧ x i ≤ z i+d*r i := hx i
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end Planar.HG
