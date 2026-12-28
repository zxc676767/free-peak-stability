import BEABase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEA
open Dimension NP NJ OP
variable {m : ℕ} {s c ε M τ : ℝ} {K A B X : Set (Space (m+2))} {p : Space (m+2)}
    {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}


private theorem cap_bounds (m : ℕ) (s c : ℝ) :
    max (YH.price (m+2) s (-c)) (max (YH.price (m+2) s c) (ICZ.priceStar (m+2) s c))
      ≤ cap m s c := by
  unfold cap
  rw [max_le_iff,max_le_iff]
  refine ⟨(le_abs_self _).trans ?_, (le_abs_self _).trans ?_, (le_abs_self _).trans ?_⟩ <;>
    linarith only [abs_nonneg (YH.price (m+2) s (-c)),abs_nonneg (YH.price (m+2) s c),
      abs_nonneg (ICZ.priceStar (m+2) s c)]

theorem test (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) μ)
    (ha : BDY.Certificate s l (fun _ => 1) (fun i => if 1-ε≤l i p then 0 else 1) μ c α)
    (Y : Set (Space (m+2))) :
    (∑ i, μ i*α i*supVal Y (l i)) ≤
      BEO.value s c K (BEO.field K Y) (BDN.artificial K p ε) := by
  have h0 (q : Dual (m+2)) : supVal ({0} : Set (Space (m+2))) q=0 := by simp [NP.supVal]
  have he : BEO.speed K {0} Y = BEO.field K Y := by
    funext ω
    simp only [BEO.speed,BEO.field,h0,sub_zero]
  simpa only [he,h0,sub_zero] using (show
      (∑ i, μ i*α i*(supVal Y (l i)-supVal {0} (l i))) ≤
        BEO.value s c K (BEO.speed K {0} Y) (BDN.artificial K p ε) from by
      rw [BEW.artificial_value hk hi hf]
      exact BDY.bound_inf (BCW.weights hf) ha _)

/-- For any polytope and either choice of velocity supports, the perturbation
has one uniform admissible scale, independent of the contact mask. -/
theorem build (hk : PR.Solid K) (hi : 0∈interior K) (hpoly : ON.Polytope K)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (A B : Set (Space (m+2))) (p : Space (m+2)) (ε : ℝ)
    (ht : 0≤τ) (hm : τ*cap m s c≤1/2) :
    ∃ X, 0∈interior X ∧ Built s c K A B X p ε (cap m s c) τ := by
  obtain ⟨ι,hι,l,μ,hf⟩ := BEX.facets hk hi hpoly
  obtain ⟨α,ha,he⟩ := BEX.dual hk hi hf hs hc A B p ε
  have hb := cap_bounds m s c
  have hp : τ*YH.price (m+2) s (-c)<1 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hb) ht).trans_lt
      (hm.trans_lt (by norm_num))
  obtain ⟨X,w,hx,hz,hg⟩ := BEX.perturb hk hf ha ht hp
  exact ⟨X,hz,hx,ι,hι,l,μ,α,w,hf,hg,fun i => (BDY.abs_bound ha i).trans hb,
    by simpa only [mul_one] using ha.2.2,he,test hk hi hf ha⟩

end Planar.BEA
