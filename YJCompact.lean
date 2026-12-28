import QCResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YJ
open Dimension ND NP NJ OP OQ BL HG QC
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} [Nontrivial (Space n)]

theorem cost_compact (h : Motion K S H d F) (b : ℕ → ℝ) (X : ℕ → Space n)
    {C : ℝ} (hc : ∀ i, cost K F (b i) (X i) ≤ C) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun i => b (p i)) atTop (𝓝 β) ∧
      Tendsto (fun i => X (p i)) atTop (𝓝 x) ∧
      Tendsto (fun i => cost K F (b (p i)) (X (p i))) atTop (𝓝 (cost K F β x)) := by
  let k := fun i j => max (1/2) (1+d j*b i)
  let Z := fun i j => d j • X i
  let u := fun i j => delta (S j) (shell (H j) (Z i j) (k i j))/d j
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i j) : 0<k i j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h₁ (i) : ∀ᶠ j in atTop, i≤j ∧ (k i j-1)/d j = b i ∧
      dist (u i j) (cost K F (b i) (X i)) < e i := by
    have ht := (h.small.mul_const (b i)).const_add (1:ℝ)
    rw [zero_mul,add_zero] at ht
    have hm : ∀ᶠ j in atTop, (k i j-1)/d j=b i := by
      filter_upwards [ht.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with j hj
      rw [show k i j=1+d j*b i from max_eq_right hj.le,add_sub_cancel_left,
        mul_div_cancel_left₀ _ (h.scale j).ne']
    have hx : Tendsto (fun j => (d j)⁻¹ • Z i j) atTop (𝓝 (X i)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun j => (inv_smul_smul₀ (h.scale j).ne' _).symm)
    exact (eventually_ge_atTop i).and (hm.and (Metric.tendsto_nhds.mp
      (h.limit (Z:=Z i) (hp i) (tendsto_const_nhds.congr' (hm.mono fun _ hj => hj.symm)) hx) _ (by unfold e; positivity)))
  choose r hr using fun i => (h₁ i).exists
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono (fun i => (hr i).1) tendsto_id
  obtain ⟨p,hv,hp'⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hu : ∀ᶠ i in atTop, u (p i) (r (p i)) ≤ C+1 := by
    filter_upwards [(he.comp hv.tendsto_atTop).eventually_lt_const zero_lt_one] with i hi
    have hg := (hr (p i)).2.2
    rw [Real.dist_eq] at hg
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (hg.trans hi).le)).trans
      (add_le_add_right (hc _) _)
  obtain ⟨q,β,x,hq,ha,hx,hf⟩ := (h.restrict hp').compact (Z:=fun i => Z (p i) (r (p i)))
    (k:=fun i => k (p i) (r (p i))) (fun _ => hp _ _) hu
  refine ⟨p ∘ q,β,x,hv.comp hq,ha.congr' (Eventually.of_forall fun i => (hr _).2.1),
    hx.congr' (Eventually.of_forall fun i => inv_smul_smul₀ (h.scale _).ne' _),?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [((he.comp (hv.comp hq).tendsto_atTop).eventually_lt_const (half_pos hε)),
    Metric.tendsto_nhds.mp hf _ (half_pos hε)] with i hi hj
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add
    ((dist_comm _ _).trans_lt ((hr (p (q i))).2.2.trans hi)) hj).trans_eq (add_halves ε))
end Planar.YJ
