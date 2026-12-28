import BEMJet
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

theorem identify (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y)
    {P : Polynomial ℝ} (h : Jet (diffPoly K X Y) P) :
    P.derivative.eval 0 = mixed K X Y := by
  let W := poly K (X+Y)-poly K X-poly K Y+Polynomial.C (volume.real K)
  have hw : W.eval 0=0 := by
    simp only [W,Polynomial.eval_add,Polynomial.eval_sub,zero hk (sum_solid hx hy),
      zero hk hx,zero hk hy,Polynomial.eval_C]
    ring
  have ht : Tendsto (fun j => W.eval (shrink j)/shrink j^2) atTop
      (𝓝 (P.derivative.eval 0)) := by
    refine (moving h).congr fun j => ?_
    have hj := shrink_in j
    have hm := sum_solid hk (solid_scaled hx hj.1)
    simp only [W,diffPoly,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_C,eval hm hy hj,eval hk (sum_solid hx hy) hj,eval hk hx hj,eval hk hy hj,
      zero hm hy,zero hk hy,smul_add,add_assoc]
    field_simp
    ring
  have hp := (OQ.second hw (fun j => (shrink_in j).1) shrink_lim ht).2
  simp only [W,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_C,
    map_zero,add_zero,Polynomial.eval_sub] at hp
  unfold mixed quad
  linarith only [hp]

theorem derivative (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    Tendsto (fun j => (lin (K+shrink j • X) Y-lin K Y)/shrink j)
      atTop (𝓝 (mixed K X Y)) := by
  obtain ⟨P,hP⟩ := jets hk hx hy
  rw [←identify hk hx hy hP]
  refine (hP (fun _ => 0) 0 tendsto_const_nhds).2.1.congr fun j => ?_
  simp only [diffPoly,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    inv_mul_eq_div,lin]

theorem symm (K X Y : Set (Space (m+2))) : mixed K X Y=mixed K Y X := by
  unfold mixed
  rw [add_comm X Y]
  ring

end Planar.BEM
