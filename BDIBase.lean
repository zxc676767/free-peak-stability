import NNWeight

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDI
open Dimension NI NN
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ} {i : ι}
  {q : Space (n+1)} {L : ℝ}

omit [Fintype ι] in
/-- Distinct genuine facets for a reference offset rule out coincident
planes at any offset with a common strictly feasible point. -/
theorem proper (href : ∀ i, Facet l b i) (hp : ∀ i, l i q<h i)
    (i : ι) (F : Frame (l i)) : Proper F.rows (F.ht h) := by
  intro j
  by_contra! he
  have hs (x : Space (n+1)) : h j-l j x=(h i-l i x)*F.coef j := by
    have hu := F.slack h j x
    rw [he,sub_self] at hu
    exact sub_eq_zero.mp hu.symm
  have hc : 0<F.coef j := pos_of_mul_pos_right
    ((sub_pos.mpr (hp j)).trans_eq (hs q)) (sub_pos.mpr (hp i)).le
  obtain ⟨x,hx,hx'⟩ := href i
  obtain ⟨y,hy,hy'⟩ := href j
  have hu := mul_lt_mul_of_pos_right ((hy' i j.2.symm).trans_eq hx.symm) hc
  linarith only [hs x,hs y,hu,hx' j j.2,hy]

theorem slope (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    Tendsto (fun t : ℝ => (volume.real (cell l (h+t • d))-volume.real (cell l h))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (d i*F.area h)) := by
  have hs := F.single_all (d:=0) (w:=d) hk hp
    (F.alternative hk (proper href hp i F)) (fun j hj => (hd j hj).symm)
  unfold NN.step at hs
  simpa only [Pi.zero_apply,smul_zero,add_zero,sub_zero] using hs

theorem redundant (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i)) (hi : ¬Facet l h i)
    (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    Tendsto (fun t : ℝ => (volume.real (cell l (h+t • d))-volume.real (cell l h))/t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz := (F.alternative hk (proper href hp i F)).resolve_left hi
  simpa only [Frame.area,hz,zero_div,mul_zero] using slope hk hp href F d hd

end Planar.BDI
