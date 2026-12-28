import NNSecond

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Finite ι]

theorem null_limit (hk : IsCompact (cell L b)) (hp : ∀ i, L i p<b i)
    (hv : volume.real (cell L h)=0) (d : ι → ℝ) :
    Tendsto (fun t => volume.real (cell L (h+t • d))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let K (t : ℝ) := cell L (h+t • d)
  let A := cell L (fun i => h i+|d i|)
  let g := fun _ : Space n => (1:ℝ)
  have ha : IsCompact A := compact_any hk hp _
  have hc (t : ℝ) : IsCompact (K t) := compact_any hk hp _
  have hg : IntegrableOn g A := integrableOn_const.mpr (Or.inr ha.measure_lt_top)
  have hj (t : ℝ) : IntegrableOn g (K t) := integrableOn_const.mpr (Or.inr (hc t).measure_lt_top)
  have hn : ∀ᵐ x ∂volume, x∉cell L h := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using
      ((ENNReal.toReal_eq_zero_iff _).mp hv |>.resolve_right (compact_any hk hp h).measure_lt_top.ne)
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), K t ⊆ A := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht hu
    refine mono fun i => add_le_add_left ?_ _
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (show 0<t from ht).le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (show t<1 from hu).le)
  have hu : Tendsto (fun t => ∫ x, (K t).indicator g x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : Space n, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖A.indicator g x‖)
      (Eventually.of_forall fun t => ((integrable_indicator_iff (hc t).measurableSet).mpr (hj t)).1)
      ?_ ((integrable_indicator_iff ha.measurableSet).mpr hg).norm ?_
    · filter_upwards [hb] with t ht
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x∈K t
      · rw [indicator_of_mem hx,indicator_of_mem (ht hx)]
      rw [indicator_of_not_mem hx,norm_zero]
      exact norm_nonneg _
    filter_upwards [hn] with x hx
    change ¬∀ i, L i x≤h i at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    have h₁ : Continuous (fun t : ℝ => h i+t*d i) := by fun_prop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(h₁.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_lt_const
      (show h i+0*d i<L i x by simpa using hi)] with t ht
    exact (indicator_of_not_mem (show x ∉ K t from fun hm => not_le.mpr ht (hm i)) g).symm
  simp only [integral_zero] at hu
  refine hu.congr ?_
  intro t
  rw [integral_indicator (hc t).measurableSet]
  simp only [g,K,setIntegral_const,smul_eq_mul,mul_one]

end Planar.NN
