import NQEdge
import NQSplit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}
variable {F G : ℝ → ℝ} {l d k : ℝ}

theorem choose_scale {L M R A B D : ℝ}
    (hR : 0<R) (hA : 0<A) (hB : 0<B) (hM : 0≤M) (hL : 0≤L)
    (hb : L≤B*M)
    (hw : ∀ r>0, r≤R → r*L ≤ 4*r*(r*(A*r*M))+D) :
    L^3 ≤ 4*(8*A+B/R^2)*M*D^2 := by
  let C := 8*A+B/R^2
  have hC : 0<C := by unfold C;positivity
  rcases hL.eq_or_lt with h|h
  · rw [←h,zero_pow (by decide : (3:ℕ)≠0)]
    positivity
  have hm := pos_of_mul_pos_right (h.trans_le hb) hB.le
  let r := Real.sqrt (L/(C*M))
  have hs : r^2=L/(C*M) := Real.sq_sqrt (by positivity)
  have he : r^2 * (C*M) = L := by rw [hs,div_mul_cancel₀ _ (by positivity)]
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r≤R := by
    apply le_of_sq_le_sq _ hR.le
    rw [hs,div_le_iff₀ (by positivity : 0<C*M)]
    have hb' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity :
      0≤8*A) : B/R^2≤C) (sq_nonneg R)
    rw [mul_div_cancel₀ _ (by positivity : R^2≠0)] at hb'
    exact hb.trans ((mul_le_mul_of_nonneg_right hb' hM).trans_eq (mul_assoc _ _ _))
  have ha' : 8*A≤C := le_add_of_nonneg_right (by positivity)
  have hl : r*L ≤ 2*D := by
    have hle := mul_le_mul_of_nonneg_right ha' (by positivity : 0≤r^3*M)
    linarith only [hw r hr hr',hle,congrArg (fun x => r*x) he]
  have hs' := pow_le_pow_left₀ (by positivity : 0≤r*L) hl 2
  calc
    L^3 = (r*L)^2 * (C*M) := by linear_combination -L^2*he
    _ ≤ (2*D)^2 * (C*M) := mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by unfold C;ring

/-- Uniform nonlinear control of the loss under bridge reconstruction. -/
theorem cubic (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∀ ⦃f : Space n → ℝ⦄, Law s f →
      Cross s u v (profile s f) (secant s u v f) →
      BL.tv f (recon s u v f)^3 ≤ C * mismatch s u v f * slack s u v f ^ 2 := by
  obtain ⟨R,hR,A,hA,hA'⟩ := local_model hn hs h
  obtain ⟨B,hB,hB'⟩ := JS.weighted hn hs h.lo h.hi
  have hv := sub_pos.mpr h.hi
  refine ⟨4*(8*A+B/R^2)*(2/(v-u))^2,by positivity,?_⟩
  intro f hf hc
  have hm : 0≤mismatch s u v f := JS.delta_nn ..
  let L := ∫ x in Ioi (0:ℝ), gap s u v f x
  have hl : 0≤L := integral_nonneg (fun x => abs_nonneg _)
  have hi := gap_int hn hs h hf
  have hb : L ≤ B * mismatch s u v f := by
    refine le_trans ?_ ((budget_split hn hs h hf hc).2.trans (hB' hc))
    exact integral_mono hi (weight_int hs hc.first (lifted_arc hn hs h hf))
      (fun x => le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  have hspl (r : ℝ) (hr : 0<r) (hr' : r≤R) :
      r*L ≤ 4*r*(r*(A*r*mismatch s u v f)) + 2/(v-u)*slack s u v f :=
    split h.hi hr (by positivity) hi (fun _ => abs_nonneg _)
      (delta_int hs hc.first (lifted_arc hn hs h hf) u v) (hA' hf hc hr hr')
  refine (pow_le_pow_left₀ (FP.tv_nonneg ..) (tv_gap hn hs h hf hc) 3).trans
    ((choose_scale hR hA hB hm hl hb hspl).trans_eq ?_)
  ring

theorem near_cubic (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∀ᶠ f in near n s,
      BL.tv f (recon s u v f)^3 ≤ C * V.errorV s f * slack s u v f ^ 2 := by
  obtain ⟨C,hC,hb⟩ := cubic hn hs h
  obtain ⟨_,_,hw⟩ := JS.near_bound hn hs h
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hw] with f hf hc hw
  rw [mul_assoc C 2]
  exact (hb hf.1 hc.2.2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw.1 hC.le) (sq_nonneg _))

end Planar.NQ
