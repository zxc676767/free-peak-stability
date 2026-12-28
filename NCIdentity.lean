import NCProfile
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

/-- Amount of the weighted discrepancy removed upon reconstruction. -/
def slack (s u v : ℝ) (f : Space n → ℝ) :=
  JS.delta n u v (profile s f) (lifted s u v f)

theorem slack_nn (s u v : ℝ) (f : Space n → ℝ) : 0 ≤ slack s u v f :=
  JS.delta_nn .. 

theorem budget_split (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    slack s u v f + JS.delta n u v (lifted s u v f) (secant s u v f) = mismatch s u v f ∧
    JS.weight n (profile s f) (lifted s u v f) ≤ JS.residual s u v f := by
  have ha := lifted_arc hn hs h hf
  constructor
  · unfold slack mismatch JS.delta
    rw [←integral_add (delta_int hs hc.first ha u v) (delta_int hs ha hc.second u v)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [←add_mul,split_abs hn hs h hf hc hy]
  · refine integral_mono_ae (weight_int hs hc.first ha) (weight_int hs hc.first hc.second) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (abs_nonneg _)).trans_eq (split_abs hn hs h hf hc hy)) (by positivity)

theorem slack_sign (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) (hy : 0<y) :
    |JS.diff n (profile s f) (lifted s u v f) y| * |q u v y| =
       JS.diff n (profile s f) (lifted s u v f) y * q u v y := by
  have he := congrArg (fun z : ℝ => z*|q u v y|) (split_abs hn hs h hf hc hy)
  dsimp only at he
  rw [add_mul,hc.sign n hy] at he
  have hd : JS.diff n (profile s f) (secant s u v f) y =
      JS.diff n (profile s f) (lifted s u v f) y + JS.diff n (lifted s u v f) (secant s u v f) y := by
    unfold JS.diff;ring
  rw [hd,add_mul,←abs_mul,←abs_mul] at he
  rw [←abs_mul]
  exact le_antisymm (by linarith only [he,le_abs_self (JS.diff n (lifted s u v f) (secant s u v f) y * q u v y)]) (le_abs_self _)

theorem identity (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    let g := recon s u v f
    let r := ratioM s u v f
    (slack s u v f = V.errorV s f - (TS.deficit n s f)^2 +
      r*((TS.deficit n s g)^2-V.errorV s g)) ∧
    |r-1| ≤ JS.residual s u v f ∧
    |r*TS.deficit n s g-TS.deficit n s f| ≤ (Center.mu n s+2)*JS.residual s u v f := by
  dsimp only
  obtain ⟨hm,ha,hv⟩ := lifted_mom hn hs h hf
  have hg := lifted_arc hn hs h hf
  have hw := (budget_split hn hs h hf hc).2
  obtain ⟨ha',hv'⟩ := profile_mom hf hn hs
  have hi := profile_mass hf hn
  have hp := ratio_pos hn hs h hf
  refine ⟨?_,?_,?_⟩
  · unfold slack JS.delta
    rw [setIntegral_congr_fun measurableSet_Ioi
      (show EqOn (fun x => |JS.diff n (profile s f) (lifted s u v f) x| * |q u v x|)
        (fun x => JS.diff n (profile s f) (lifted s u v f) x*q u v x) (Ioi 0)
        from fun _ hx => slack_sign hn hs h hf hc hx),
      (diff_quad hs hc.first hg u v).2,quad_mom h (hm.symm ▸ hp : 0<BP.moment n (lifted s u v f) 0),
      quad_mom h (hi.symm ▸ zero_lt_one : 0<BP.moment n (profile s f) 0),
      hm,ha,hv,hi,←ha',←hv']
    unfold V.errorV TS.deficit
    ring
  · rw [←hm,←hi]
    exact (moment_small hs hc.first hg (by omega)).trans hw
  · have hl := loss_diff hs hc.first hg hi
    rw [hm,ha,←ha'] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hw (by have hp' := (V.coeff_aux hs).1; positivity))
end Planar.NC
