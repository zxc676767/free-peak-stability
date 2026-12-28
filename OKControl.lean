import OKUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {v H R D : ℝ}

def major (s u R C : ℝ) := max (shiftC s u) (vertexC s u R) * budget s u C

theorem joint_control (hs : 0<1+2*s) (hu : 0<u) (hC : 0<C) :
    ∃ D>0, ∀ᶠ q in around u, ∀ (g : E → ℝ), Law s g →
      tv (lawFn s q.1 q.2) g ≤ C*q.2 → ∀ (z : E) (K : Set E), Solid K → 0∈K →
      g=TD.gauge s (M g) K z →
        |T (-s) (shift (lawFn s q.1 q.2) g)| ≤ D*q.2 ∧ ‖z‖ ≤ D*q.2 := by
  obtain ⟨R,hR⟩ := (LB.compact (u+1) 0 (T s 4)).isBounded.subset_closedBall 0
  let R' := max 1 R
  have hR' : 0<R' := zero_lt_one.trans_le (le_max_left _ _)
  have hb := hR.trans (Metric.closedBall_subset_closedBall (show R≤R' from le_max_right _ _))
  have hB := budget_pos hs hu hC
  have hV := Vmin_pos hu s
  have hZ : 0<vertexC s u R' := div_pos (by positivity) (mul_pos (gap_pos s) hV)
  let D := major s u R' C + 1
  have hD : major s u R' C<D := lt_add_one _
  have hD' : 0<D := (mul_pos (hZ.trans_le (le_max_right (shiftC s u) _)) hB).trans hD
  have hM := (mass_pos hs hu zero_le_one).ne'
  have hT := T_pos s one_pos
  have hV' := vol_pos hu
  have hB' : ContinuousAt (fun q : ℝ×ℝ => budget s q.1 C) (u,0) := by
    unfold budget
    have hm : ContinuousAt (fun q : ℝ×ℝ => LB.mass s q.1 1) (u,0) := by
      unfold LB.mass V₀;fun_prop
    exact continuousAt_const.add (continuousAt_const.div
      ((continuousAt_const.div hm hM).mul continuousAt_const)
        (mul_ne_zero (one_div_ne_zero hM) (Real.exp_ne_zero _)))
  have hd : ContinuousAt (fun q : ℝ×ℝ => major s q.1 R' C) (u,0) := by
    have hv := gap_pos s
    unfold major shiftC vertexC Vmin V₀;fun_prop (disch:=positivity)
  have ha : ContinuousAt (fun q : ℝ×ℝ =>
      2*radius_err s q.1 (budget s q.1 C*q.2)/sep s) (u,0) := by
    unfold radius_err V₀;fun_prop (disch:=positivity)
  have hq : ContinuousAt (fun q : ℝ×ℝ => shiftC s q.1*(budget s q.1 C*q.2)) (u,0) := by
    unfold shiftC V₀;fun_prop (disch:=positivity)
  have hx : ContinuousAt (fun q : ℝ×ℝ => Vmin q.1 s/8-budget s q.1 C*q.2) (u,0) := by
    unfold Vmin V₀;fun_prop
  refine ⟨D,hD',?_⟩
  filter_upwards [around_good hu s 0,(hd.tendsto.mono_left (around_le u)).eventually
      (eventually_lt_nhds hD),
    (ha.tendsto.mono_left (around_le u)).eventually (eventually_lt_nhds
      (show 2*radius_err s u (budget s u C*0)/sep s<1/2 by norm_num [radius_err])),
    (hq.tendsto.mono_left (around_le u)).eventually (eventually_lt_nhds
      (show shiftC s u*(budget s u C*0)<1 by norm_num)),
    (hx.tendsto.mono_left (around_le u)).eventually (eventually_gt_nhds
      (show 0<Vmin u s/8-budget s u C*0 by linarith)),
    (show Tendsto Prod.fst (around u) (𝓝 u) from tendsto_fst).eventually
      (eventually_lt_nhds (lt_add_one u))] with q hq hd ha he' hx hu'
  intro g hg he z K hK h₀ hG
  obtain ⟨hv,hg',hg'',_⟩ := hq
  have hx := sub_pos.mp hx
  obtain ⟨A,B,h⟩ := two_levels hs hv hg'.le hg''
    (lt_trans hx (by linarith only [Vmin_pos hv s])) hg he hK h₀ hG
  obtain ⟨hτ,hfit⟩ := h.solve_fit hv (Real.exp_pos _) hK ha.le he'.le
  have hsub : LB.slice q.1 0 (T s 4) ⊆ Metric.closedBall (0:E) R' := by
    rintro x ⟨hx,hl,hr⟩
    exact hb ⟨hx,hl,by linarith only [hr,mul_le_mul_of_nonneg_right hu'.le hx.1]⟩
  have hz := h.vertex hv (Real.exp_pos _) hK hx.le hR' hsub hfit
  have hh := mul_le_mul_of_nonneg_right hd.le hg'.le
  unfold major at hh
  rw [mul_assoc] at hh
  have hw := mul_nonneg (budget_pos hs hv hC).le hg'.le
  exact ⟨hτ.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hw).trans hh),
    hz.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hw).trans hh)⟩

end Planar.OK
