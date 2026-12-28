import BDKMax
import BDIResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDK
open Dimension NI
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ}
  {p : Space (n+1)} {L : ℝ}

theorem exists_min (hk : PR.Solid (cell l b)) (hp : ∀ i, l i p<b i)
    (hf : ∀ i, Facet l b i) (hm : ∀ i, 0<μ i) (hbal : ∀ x, ∑ i, μ i*l i x=0) :
    ∃ (h : ι → ℝ) (q : Space (n+1)), IsCompact (cell l h) ∧ (∀ i, l i q<h i) ∧
      volume.real (cell l h)=1 ∧ 0<(∑ i, μ i*h i) ∧
      ∀ d : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
        (∑ i, μ i*h i)*(volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ)) ≤
          (∑ i, μ i*h i)+t*(∑ i, μ i*d i) := by
  obtain ⟨h,hh,hv,hmax⟩ := largest hk hp hf hm hbal
  let V := volume.real (cell l h)
  let L := (V^(1/((n+1:ℕ):ℝ)))⁻¹
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  have hL : 0<L := inv_pos.mpr (Real.rpow_pos_of_pos hv _)
  let H := L • h
  have hcost : bill μ H=L := by rw [show H=L • h from rfl,bill_scale,hh.2,mul_one]
  have h₁ : volume.real (cell l H)=1 := by
    unfold H
    rw [cell_smul _ _ hL,smul_volume _ hL.le]
    unfold L V
    rw [inv_pow,←Real.rpow_mul_natCast hv.le,one_div_mul_cancel hn,Real.rpow_one,
      inv_mul_cancel₀ hv.ne']
  have hc := compact_any hk.compact hp H
  obtain ⟨q,hq⟩ := NN.exists_strict hc (proper hp hf H) (h₁.trans_ne one_ne_zero)
  refine ⟨H,q,hc,hq,h₁,hL.trans_eq hcost.symm,?_⟩
  intro d
  have hs (t : ℝ) : bill μ (H+t • d)=bill μ H+t*bill μ d := by
    rw [←bill_scale]
    simp only [bill,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have ht : Tendsto (fun t : ℝ => bill μ (H+t • d)) (𝓝[>] 0) (𝓝 L) := by
    simp only [hs,hcost]
    simpa using (show Continuous (fun t : ℝ => L+t*bill μ d) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [NN.strict_near hq d,ht.eventually_const_lt hL] with t hu hx
  change 0<bill μ (H+t • d) at hx
  change bill μ H*(volume.real (cell l (H+t • d)))^(1/((n+1:ℕ):ℝ)) ≤ bill μ H+t*bill μ d
  rw [←hs,hcost]
  have he := Real.rpow_le_rpow measureReal_nonneg (optimal hbal hmax hu hx)
    (show 0≤1/((n+1:ℕ):ℝ) by positivity)
  rw [Real.mul_rpow (pow_pos hx _).le hv.le,←Real.rpow_natCast_mul hx.le,
    mul_one_div_cancel hn,Real.rpow_one] at he
  exact (mul_le_mul_of_nonneg_left he hL.le).trans_eq
    (by unfold L V; rw [mul_left_comm,inv_mul_cancel₀ (Real.rpow_pos_of_pos hv _).ne',mul_one])

omit [Fintype ι] in
theorem strict (hk : PR.Solid (cell l b)) (hf : ∀ i, Facet l b i) :
    ∃ p, ∀ i, l i p<b i := by
  obtain ⟨q,hq⟩ := hk.nonempty
  have hc : IsCompact (cell l (off l b q)) := by
    rw [off_cell]
    exact hk.compact.image (continuous_const.add continuous_id)
  obtain ⟨x,hx⟩ := exists_ne (0:Space (n+1))
  obtain ⟨j,hj⟩ := NI.positive_row hc (fun i => sub_nonneg.mpr (hq i)) hx
  apply NN.exists_strict hk.compact _ hk.pos.ne'
  intro i
  by_cases he : i=j
  · subst i
    by_cases hb : 0=b j
    · exact ⟨x,hj.ne'.trans_eq hb⟩
    exact ⟨0,(map_zero (l j)).trans_ne hb⟩
  obtain ⟨y,_,hy⟩ := hf j
  exact ⟨y,(hy i he).ne⟩

/-- The unit-volume solution has all prescribed facets, with masses
proportional to the input weights in every admissible coordinate chart. -/
theorem solve (hk : PR.Solid (cell l b))
    (hf : ∀ i, Facet l b i) (hm : ∀ i, 0<μ i) (hbal : ∀ x, ∑ i, μ i*l i x=0) :
    ∃ (h : ι → ℝ) (q : Space (n+1)), IsCompact (cell l h) ∧ (∀ i, l i q<h i) ∧
      volume.real (cell l h)=1 ∧ 0<(∑ i, μ i*h i) ∧
      (∀ i, Facet l h i) ∧
      (∀ i, ∀ F : NN.Frame (l i), (∑ j, μ j*h j)*F.area h/((n+1:ℕ):ℝ)=μ i) ∧
      ∀ d : ι → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
        (∑ i, μ i*h i)*(volume.real (cell l (h+t • d)))^(1/((n+1:ℕ):ℝ)) ≤
          (∑ i, μ i*h i)+t*(∑ i, μ i*d i) := by
  obtain ⟨p,hp⟩ := strict hk hf
  obtain ⟨h,q,hc,hq,hone,hL,hmin⟩ := exists_min hk hp hf hm hbal
  exact ⟨h,q,hc,hq,hone,hL,BDI.minimizer hc hq hf hm hmin hone,
    fun _ F => BDI.station hc hq hf F hmin hone,hmin⟩

end Planar.BDK
