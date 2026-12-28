import BEYLocal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEY
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r : ℝ} {F : Dir (m+2) → ℝ}

/-- Local characterization using simultaneous neighborhoods of the
body, the mark and the optimal ratio. -/
theorem shape_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    Shape s K p ↔ ∀ ε : ℝ, 0<ε → ∃ X Y z r, Sample s X Y z r ∧
      hausdorffDist K X<ε ∧ dist z p<ε ∧ BDP.C m s-ε<r := by
  constructor
  · rintro ⟨X,Y,z,r,hK,hp,hC,hh⟩ ε hε
    obtain ⟨j,hj,hj',hr⟩ := ((Tendsto.eventually_lt_const hε hK).and
      ((Metric.tendsto_nhds.mp hp ε hε).and
        (hC.eventually_const_lt (sub_lt_self _ hε)))).exists
    exact ⟨X j,Y j,z j,r j,hh j,hj,hj',hr⟩
  intro h
  choose X Y z r hS hK hp hr using fun j => h (OQ.shrink j) (OQ.shrink_in j).1
  refine ⟨X,Y,z,r,squeeze_zero (fun _ => hausdorffDist_nonneg)
    (fun j => (hK j).le) OQ.shrink_lim,?_,?_,hS⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun j => (hp j).le) OQ.shrink_lim)
  have hl := OQ.shrink_lim.const_sub (BDP.C m s)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun j => (hr j).le) (fun j => BDP.rate_le hs (hS j).rate)

/-- No neighborhood of an extremal marked shape can have all its
genuine finite ratios bounded away from the optimal constant. -/
theorem shape (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : 0<BDP.C m s) (he : 0<E)
    (hI : I=2*BDP.C m s*Real.sqrt E) (ht : Tests s I E K p) :
    Shape s K p := by
  refine (shape_iff hs).mpr fun ε hε => ?_
  by_contra h
  push_neg at h
  let R := max 0 (BDP.C m s-ε)
  have hl : R < BDP.C m s := max_lt hc (sub_lt_self _ hε)
  have hu := local_price hs ht (le_max_left 0 (BDP.C m s-ε)) hε
    (fun X Y z r hr hx hz => (h X Y z r hr hx hz).trans (le_max_right _ _))
  rw [hI] at hu
  exact not_le.mpr (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hl (by norm_num : (0:ℝ)<2)) (Real.sqrt_pos.mpr he)) hu

theorem extremal (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : 0<BDP.C m s)
    (he : 0<OR.relaxed K F) (hv : volume.real K=1)
    (hmodel : IGH.model s K F p = BDP.C m s)
    (ht : Tests s (IGM.peak s K F p) (OR.relaxed K F) K p) :
    Shape s K p := by
  rw [IGH.model,hv,mul_one,div_eq_iff (Real.sqrt_pos.mpr he).ne'] at hmodel
  exact shape hs hc he (by linarith only [hmodel]) ht

end Planar.BEY
