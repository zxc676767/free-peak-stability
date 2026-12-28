import BDIBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDI
open Dimension NI NN
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ} {i : ι}
  {q : Space (n+1)} {L : ℝ}

/-- The two directional limits agree, including at a redundant row. -/
theorem derivative (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    HasDerivAt (fun t : ℝ => volume.real (cell l (h+t • d))) (d i*F.area h) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,←nhdsLT_sup_nhdsGT,tendsto_sup]
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div]
  refine ⟨?_,slope hk hp href F d hd⟩
  have h₁ := slope hk hp href F (-d) (fun j hj => by simp [hd j hj])
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a:=(0:ℝ)))
  simpa only [Function.comp_def,Pi.neg_apply,neg_mul,neg_neg,neg_smul,smul_neg,div_neg,
    neg_div] using (h₁.comp hn).neg

theorem inactive (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (hi : ¬Facet l h i) (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    HasDerivAt (fun t : ℝ => volume.real (cell l (h+t • d))) 0 0 := by
  have hz := (F.alternative hk (proper href hp i F)).resolve_left hi
  simpa only [Frame.area,hz,zero_div,mul_zero] using derivative hk hp href F d hd

theorem radius_slope (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (hone : volume.real (cell l h)=1) (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    Tendsto (fun t : ℝ => ((volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ))-1)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (d i*F.area h*(1/((n+1:ℕ):ℝ)))) := by
  have hz : volume.real (cell l (h+(0:ℝ) • d))≠0 := by simp [hone]
  have hu := ((derivative hk hp href F d hd).rpow_const
    (p:=1/((n+1:ℕ):ℝ)) (Or.inl hz)).tendsto_slope_zero_right
  simpa only [zero_add,zero_smul,add_zero,hone,Real.one_rpow,mul_one,one_mul,
    smul_eq_mul,inv_mul_eq_div,mul_comm,mul_assoc,mul_left_comm] using hu

end Planar.BDI
