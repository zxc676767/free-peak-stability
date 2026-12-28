import IIRClose
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA IAC
variable {n : ℕ} {K : Set (Space n)}
  {S : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

/-- One choice for every index, with the mark, Hausdorff convergence, and
the prescribed L¹ power expansion on the full sequence. -/
theorem Possible.diagonal (h : Possible K S d Z F) :
    ∃ U : ℕ → Set (Space n),
      (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
      OQ.Near K U ∧
      Tendsto (fun j => ∫ ω, price K (S j) (U j) (d j) F ω ∂σ n) atTop (𝓝 0) := by
  let q := fun j (T : Set (Space n)) => ∫ ω, price K (S j) T (d j) F ω ∂σ n
  let L := fun j => {e : ℝ | ∃ T, Valid K T (Z j) e ∧ q j T<e}
  have hb (j : ℕ) : BddBelow (L j) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,⟨_,_,_,hd⟩,_⟩
    exact hausdorffDist_nonneg.trans hd.le
  have hmin (j : ℕ) : ∃ T, (L j).Nonempty →
      Valid K T (Z j) (sInf (L j)+1/((j:ℝ)+1)) ∧ q j T<sInf (L j)+1/((j:ℝ)+1) := by
    by_cases hj : (L j).Nonempty
    · obtain ⟨a,⟨T,⟨hs,hz,hm,hd⟩,hq⟩,_,hl⟩ := (isGLB_csInf hj (hb j)).exists_between
        (lt_add_of_pos_right _ (by positivity : 0<1/((j:ℝ)+1)))
      exact ⟨T,fun _ => ⟨⟨hs,hz,hm,hd.trans hl⟩,hq.trans hl⟩⟩
    exact ⟨K,fun h' => False.elim (hj h')⟩
  choose U hu using hmin
  have hn : ∀ᶠ j in atTop, (L j).Nonempty :=
    (h 1 zero_lt_one).mono fun j hj => ⟨1,hj⟩
  have hh (e : ℝ) (he : 0<e) : ∀ᶠ j in atTop,
      hausdorffDist K (U j)<e ∧ q j (U j)<e := by
    filter_upwards [h _ (half_pos he),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos he)] with j hj hj'
    have hm : e/2∈L j := hj
    obtain ⟨hv,hq⟩ := hu j ⟨_,hm⟩
    have hl := (add_lt_add_of_le_of_lt (csInf_le (hb j) hm) hj').trans_eq (add_halves e)
    exact ⟨hv.2.2.2.trans hl,hq.trans hl⟩
  refine ⟨U,?_,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [hn] with j hj
    obtain ⟨⟨hs,hz,hm,_⟩,_⟩ := hu j hj
    exact ⟨hs,hz,hm⟩
  · intro e he
    filter_upwards [hh e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
    exact hj.1
  intro e he
  filter_upwards [hh e he] with j hj
  have hp : 0≤q j (U j) := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact hj.2

end Planar.IIR
