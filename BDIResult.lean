import BDIDeriv

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDI
open Dimension NI NN
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ} {i : ι}
  {q : Space (n+1)} {L : ℝ}

theorem optimal_le (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (hmin : ∀ d : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      L*(volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ)) ≤ L+t*(∑ j, μ j*d j))
    (hone : volume.real (cell l h)=1)
    (d : ι → ℝ) (hd : ∀ j, j≠i → d j=0) :
    L*(d i*F.area h*(1/((n+1:ℕ):ℝ))) ≤ ∑ j, μ j*d j := by
  apply le_of_tendsto ((radius_slope hk hp href F hone d hd).const_mul L)
  filter_upwards [self_mem_nhdsWithin,hmin d] with t ht hh
  change 0<t at ht
  rw [← mul_div_assoc,div_le_iff₀ ht]
  linarith only [hh]

theorem station (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (F : Frame (l i))
    (hmin : ∀ d : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      L*(volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ)) ≤ L+t*(∑ j, μ j*d j))
    (hone : volume.real (cell l h)=1) :
    L*F.area h/((n+1:ℕ):ℝ)=μ i := by
  let d (a : ℝ) := fun j => if j=i then a else 0
  have hu (a : ℝ) := optimal_le hk hp href F hmin hone (d a)
    (fun j hj => if_neg hj)
  have hp' := hu 1
  have hm' := hu (-1)
  simp only [d,if_true,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ] at hp' hm'
  simp only [div_eq_mul_inv] at hp' hm' ⊢
  linarith only [hp',hm']

/-- Every offset constraint at the minimum is a genuine facet. The
reference offsets are used only to exclude coincident supporting planes. -/
theorem minimizer (hk : IsCompact (cell l h)) (hp : ∀ i, l i q<h i)
    (href : ∀ i, Facet l b i) (hm : ∀ i, 0<μ i)
    (hmin : ∀ d : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      L*(volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ)) ≤ L+t*(∑ j, μ j*d j))
    (hone : volume.real (cell l h)=1) :
    ∀ i, Facet l h i := by
  intro i
  have hi : l i≠0 := by
    intro he
    have h₀ := hp i
    rw [he] at h₀
    let d : ι → ℝ := fun j => if j=i then (-1:ℝ) else 0
    have hu : 0<(h i) := h₀
    have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), t<h i := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)
    obtain ⟨t,ht,ht',hh⟩ := (eventually_mem_nhdsWithin.and (hv.and (hmin d))).exists
    have hs : cell l (h+t • d) = cell l h := by
      ext x
      constructor
      · intro hx j
        by_cases hj : j=i
        · subst j; rw [he];exact hu.le
        simpa [d,hj] using hx j
      intro hx j
      by_cases hj : j=i
      · subst j
        simp only [d,he,Pi.add_apply,Pi.smul_apply,ite_true,smul_eq_mul,mul_neg,mul_one,
          ContinuousLinearMap.zero_apply]
        linarith only [ht']
      simpa [d,hj] using hx j
    simp [hs,hone,d,mul_ite] at hh
    exact (not_le_of_gt (mul_pos (show 0<t from ht) (hm i))) (by linarith only [hh])
  obtain ⟨F⟩ := frame_exists hi
  rcases F.alternative hk (proper href hp i F) with hf|hz
  · exact hf
  have hs := station hk hp href F hmin hone
  rw [Frame.area,hz,zero_div,mul_zero,zero_div] at hs
  exact ((hm i).ne hs).elim

end Planar.BDI
