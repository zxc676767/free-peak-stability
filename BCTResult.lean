import BCTPrice

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCT
open BCL YH ICZ
variable {n : ℕ} {s c : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- Facet price at test parameter c and residual vector y. -/
def game (n : ℕ) (s : ℝ) (h m : ι → ℝ) (c : ℝ) (y : ι → ℝ) :=
  cost (price (n+1) s (-c)) (fun i => negPrice (n+1) s c (h i)) m y

theorem joint (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (h m : ι → ℝ) :
    ContinuousOn (Function.uncurry (game n s h m)) (Ioo (-1:ℝ) 1 ×ˢ univ) := by
  let D := Ioo (-1:ℝ) 1 ×ˢ (univ : Set (ι → ℝ))
  have hp : ContinuousOn (fun x : ℝ × (ι → ℝ) => price (n+1) s (-x.1)) D :=
    (price_cont (by omega) hs).comp continuous_fst.neg.continuousOn
      (fun _ hx => YJ.flip hx.1)
  have hq (i) : ContinuousOn (fun x : ℝ × (ι → ℝ) => negPrice (n+1) s x.1 (h i)) D :=
    (negative_continuous hn hs (h i)).comp continuous_fst.continuousOn fun _ hx => hx.1
  change ContinuousOn (fun x : ℝ × (ι → ℝ) => ∑ i,
    m i*charge (price (n+1) s (-x.1)) (negPrice (n+1) s x.1 (h i)) (x.2 i)) D
  apply continuousOn_finset_sum
  intro i _
  have he : Continuous (fun x : ℝ × (ι → ℝ) => x.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact continuousOn_const.mul (((he.max continuous_const).continuousOn.mul hp).add
    ((he.neg.max continuous_const).continuousOn.mul (hq i)))

theorem concave (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (h : ι → ℝ)
    (hm : ∀ i, 0≤m i) (y : ι → ℝ) :
    ConcaveOn ℝ (Ioo (-1:ℝ) 1) (fun c => game n s h m c y) := by
  have hi (i) : ConcaveOn ℝ (Ioo (-1:ℝ) 1) (fun c =>
      m i * charge (price (n+1) s (-c)) (negPrice (n+1) s c (h i)) (y i)) :=
    ConcaveOn.smul (hm i) ((ConcaveOn.smul (le_max_right (y i) 0)
      (positive_concave (by omega) hs)).add (ConcaveOn.smul (le_max_right (-(y i)) 0)
        (negative_concave hn hs (h i))))
  refine ⟨convex_Ioo _ _,?_⟩
  intro c hc d hd u v hu hv huv
  unfold game cost
  rw [smul_eq_mul,smul_eq_mul,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hi i).2 hc hd hu hv huv

theorem convex (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (h : ι → ℝ)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1) :
    ConvexOn ℝ univ (game n s h m c) := by
  obtain ⟨hp,hq⟩ := prices hn hs hc
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv _
  unfold game
  exact (cost_add hp (fun i => hq (h i)) hm (u • x) (v • y)).trans_eq
    (by rw [cost_hom _ _ _ _ hu,cost_hom _ _ _ _ hv];rfl)

end Planar.BCT

