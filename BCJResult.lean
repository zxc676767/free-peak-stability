import BCJSupport
import BCJDiff

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCJ
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- Differentiate the finite sum directly, allowing signed weights. -/
theorem derivative (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (k m y : ι → ℝ) :
    HasDerivAt (fun t => game n s k m t y) (slope n s k m c y) c := by
  obtain ⟨hp,hq⟩ := coeff_cont hn hs hc
  have hpos : HasDerivAt (fun t => price (n+1) s (-t))
      (q (n+1) s-a (n+1) s (-c)) c :=
    from_support hc hp (fun _ hx _ hy => pos_support hn hs hx hy)
  have hneg (i) : HasDerivAt (fun t => negPrice (n+1) s t (k i))
      (negSlope (n+1) s c (k i)) c :=
    from_support hc (hq (k i)) (fun _ hx _ hy => neg_support hn hs hx hy (k i))
  unfold game slope cost
  refine HasDerivAt.sum (A:=fun i t =>
    m i * charge (price (n+1) s (-t)) (negPrice (n+1) s t (k i)) (y i)) ?_
  intro i _
  exact HasDerivAt.const_mul (m i)
    ((hpos.const_mul (max (y i) 0)).add ((hneg i).const_mul (max (-(y i)) 0)))

theorem stationary (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k y : ι → ℝ) :
    (∀ t∈Ioo (-1:ℝ) 1, game n s k m t y ≤ game n s k m c y) ↔ slope n s k m c y=0 := by
  constructor
  · intro h
    have hmax : IsLocalMax (fun t => game n s k m t y) c := by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with t ht
      exact h t ht
    exact hmax.hasDerivAt_eq_zero (derivative hn hs hc k m y)
  intro h t ht
  simpa only [h,mul_zero,add_zero] using support hn hs hm hc ht k y

end Planar.BCJ
