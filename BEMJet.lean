import BEMBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

def diffPoly (K X Y : Set (Space (m+2))) (j : ℕ) :=
  Polynomial.C (shrink j)⁻¹ * (poly (K+shrink j • X) Y - poly K Y)

theorem finger (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => (diffPoly K X Y j).eval t) atTop (𝓝 (lin (K+t • Y) X)) := by
  have hh := sum_solid hk (solid_scaled hy ht.1)
  have hs : Tendsto shrink atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrink_lim,Eventually.of_forall fun j => (shrink_in j).1⟩
  refine ((first hh hx).comp hs).congr fun j => ?_
  have hm := sum_solid hk (solid_scaled hx (shrink_in j).1)
  simp only [diffPoly,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    eval hm hy ht,eval hk hy ht,Function.comp_apply,inv_mul_eq_div,add_right_comm K (shrink j • X)]

theorem jets (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    ∃ P, Jet (diffPoly K X Y) P := by
  have hd (j) : (diffPoly K X Y j).natDegree≤m+2 := by
    have hm := sum_solid hk (solid_scaled hx (shrink_in j).1)
    exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_sub_le ..).trans
      (max_le (OQ.degree hm (sum_solid hm hy)) (OQ.degree hk (sum_solid hk hy))))
  obtain ⟨P,_,hP⟩ := jet_exists (Ioo_infinite zero_lt_one) hd (fun t ht => finger hk hx hy ht)
  exact ⟨P,hP⟩

theorem moving {P : Polynomial ℝ} {V : ℕ → Polynomial ℝ} (hV : Jet V P) :
    Tendsto (fun j => ((V j).eval (shrink j)-(V j).eval 0)/shrink j) atTop
      (𝓝 (P.derivative.eval 0)) := by
  choose f hf he using fun j => exists_hasDerivAt_eq_slope (V j).eval (V j).derivative.eval
    (shrink_in j).1 (V j).continuous.continuousOn (fun x _ => (V j).hasDerivAt x)
  have hu := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds shrink_lim
    (fun j => (hf j).1.le) (fun j => (hf j).2.le)
  exact (hV f 0 hu).2.1.congr fun j => by rw [he j,sub_zero]

end Planar.BEM
