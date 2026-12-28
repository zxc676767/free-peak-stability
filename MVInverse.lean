import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Local inversion with positive coefficients. The auxiliary first
coordinate is preserved. The inverse of the vertical level has tangent
(1,0), so all prescribed linear inequalities hold for small positive times. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

theorem positive_right {f : ℝ → ℝ} (h0 : f 0 = 0) {a : ℝ} (ha : 0 < a)
    (h : HasDerivAt f a 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  filter_upwards [self_mem_nhdsWithin,h.tendsto_slope_zero_right.eventually
    (lt_mem_nhds ha)] with t ht hh
  change 0 < t⁻¹ • (f (0+t) - f 0) at hh
  rw [smul_eq_mul,h0,sub_zero,zero_add] at hh
  exact pos_of_mul_pos_right hh (inv_pos.mpr (show 0 < t from ht)).le

theorem local_open {F : ℝ × E → E} (hF : HasStrictFDerivAt F (ContinuousLinearMap.snd ℝ ℝ E) 0)
    {l : ι → ℝ × E →L[ℝ] ℝ} (hl : ∀ i, 0 < l i (1,0))
    {U : Set (ℝ × E)} (hu : U ∈ 𝓝 0) :
    F 0 ∈ interior (F '' {x | x ∈ U ∧ ∀ i, 0 < l i x}) := by
  let A : ℝ × E → ℝ × E := fun x => (x.1,F x)
  let B := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have ha : HasStrictFDerivAt A (B : ℝ × E →L[ℝ] ℝ × E) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt.prodMk hF
  let e := ha.toPartialHomeomorph A
  let line : ℝ → ℝ × E := fun t => (t,F 0)
  let g : ℝ → ℝ × E := e.symm ∘ line
  have hg : g 0 = 0 := ha.localInverse_apply_image
  have hd : HasDerivAt line (1,0) 0 := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have hd' : HasFDerivAt (e.symm : ℝ × E → ℝ × E) (ContinuousLinearMap.id ℝ _) (line 0) :=
    ha.to_localInverse.hasFDerivAt
  have hdg : HasDerivAt g (1,0) 0 := hd'.comp_hasDerivAt 0 hd
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < l i (g t) := by
    apply eventually_all.mpr
    intro i
    exact positive_right (f:=l i ∘ g) (by simp [hg]) (hl i)
      ((l i).hasFDerivAt.comp_hasDerivAt _ hdg)
  let V := interior U ∩ ⋂ i, {x | 0 < l i x}
  have hv : IsOpen V := isOpen_interior.inter (isOpen_iInter_of_finite
    fun i => isOpen_lt continuous_const (l i).continuous)
  have hu' : interior U ∈ 𝓝 (g 0) := by
    rw [hg]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hu)
  have ht : e.target ∈ 𝓝 (line 0) :=
    e.open_target.mem_nhds ha.image_mem_toPartialHomeomorph_target
  obtain ⟨t,h1,h2,h3⟩ := (hpos.and ((hdg.continuousAt.continuousWithinAt.eventually
    (show ∀ᶠ p in 𝓝 (g 0), p ∈ interior U from hu')).and
    (hd.continuousAt.continuousWithinAt.eventually
    (show ∀ᶠ p in 𝓝 (line 0), p ∈ e.target from ht)))).exists
  have hp : g t ∈ V := ⟨h2,mem_iInter.mpr h1⟩
  have ho := e.isOpen_image_of_subset_source (hv.inter e.open_source) inter_subset_right
  have hm : (t,F 0) ∈ e '' (V ∩ e.source) :=
    ⟨g t,⟨hp,e.map_target h3⟩,e.right_inv h3⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hh := ((continuous_const.prodMk continuous_id :
    Continuous (fun y : E => (t,y))).continuousAt (x:=F 0)).preimage_mem_nhds (ho.mem_nhds hm)
  apply mem_of_superset hh
  rintro y ⟨x,⟨⟨hxu,hxl⟩,_⟩,hx⟩
  exact ⟨x,⟨interior_subset hxu,mem_iInter.mp hxl⟩,congrArg Prod.snd hx⟩

end Planar.MT.Var
