import PDPoint
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

theorem integrable_price (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s))
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d r j (G j)) :
    ∀ᶠ j in atTop, Integrable (price s u v (F j) (G j)) := by
  filter_upwards [hg,hf.eventually (near_data 2 s),hf.eventually (near_cross (by decide) hs h)]
    with j hj hf' hc
  exact (NA.cost_bound (by decide) hs hf'.1 hc.2.2 hj.1).1

theorem positive (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j)
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d r j (G j))
    (hl : Samples (testCost s u v F P D l d) L) (hb : Dominated s u v F G r C) :
    IntegrableOn (weighted s L) (Ioi 0) ∧
    Tendsto (fun j => (∫ y in Ioi (0:ℝ), price s u v (F j) (G j) y)/rate s F j)
      atTop (𝓝 ((target 2 s)^2 * ∫ y in Ioi (0:ℝ), weighted s L y)) := by
  have hi := envelope_int hs C
  have ht := (shift_limit hs h hf hd r).1
  have hp {x : ℝ} (hx : 0<x) := pointwise hs h hf ht hg hl hx
  have hm : ContinuousOn (weighted s L) (Ioi 0) :=
    ((continuous_id.neg.rexp.mul ((T_continuous s).pow 2)).continuousOn).mul hl.cont
  constructor
  · have he : 0<(target 2 s)^2 := sq_pos_of_pos (target_pos hs)
    refine (hi.div_const ((target 2 s)^2)).mono'
      (hm.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0<y := hy
    have ht' := ht.neg
    rw [neg_zero] at ht'
    change ‖weighted s L y‖ ≤ envelope s C y/(target 2 s)^2
    rw [le_div_iff₀ he,mul_comm,←Real.norm_of_nonneg he.le,←norm_mul]
    apply le_of_tendsto (hp hy').norm
    filter_upwards [hf.eventually (near_data 2 s),hb,ht'.eventually_lt_const hy'] with j hj hu hv
    exact term_bound hj.1 (hd j) (hu y hy' hv.ne')
  have hm' := integrable_price hs h hf hg
  have hh : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      ‖term s u v F G j y‖ ≤ envelope s C y := by
    filter_upwards [hb,hf.eventually (near_data 2 s)] with j hj hk
    have hn : ∀ᵐ y : ℝ, y≠ -clockShift s u v F r j := by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hn] with y hy hne
    exact term_bound hk.1 (hd j) (hj y hy hne)
  have hr := tendsto_integral_filter_of_dominated_convergence (F:=term s u v F G)
    (f:=fun y => (target 2 s)^2*weighted s L y) (envelope s C)
    (hm'.mono fun j hj => (hj.div_const (rate s F j)).aestronglyMeasurable.restrict) hh hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hp hy)
  simpa only [term,integral_const_mul,integral_div] using hr
end Planar.PD
