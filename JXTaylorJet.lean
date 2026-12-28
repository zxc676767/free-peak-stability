import CapSign

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Cap (coeff)
variable {p : ℝ}

/-- The coefficient of the first omitted binomial term. -/
abbrev omitted (n : ℕ) := coeff n (n+1)

theorem omitted_eq (n : ℕ) (p : ℝ) :
    omitted n p = p*(∏ j ∈ Finset.range n, (p+(j+1:ℝ))) / ((n+1).factorial:ℝ) := by
  rw [omitted,Cap.cap_coeff_top,Cap.falling_range]

theorem base (n : ℕ) : Cap.P n 0 = fun _ => 1 := by
  ext p
  rw [Cap.P,Finset.sum_range_succ']
  simp [coeff]

theorem positive (n : ℕ) (p : ℝ) :
    ∀ᶠ c : ℝ in 𝓝 0, 0 < 1+c ∧ 0 < Cap.P n c p := by
  have ht : Continuous (fun c : ℝ => 1+c) := by fun_prop
  exact (continuousAt_const.eventually_lt ht.continuousAt (by norm_num : (0:ℝ) < 1+0)).and
    (continuousAt_const.eventually_lt (Cap.diff_c n p).continuous.continuousAt
      (by simp [base]))

theorem coeff_smooth (n : ℕ) : ContDiff ℝ 2 (omitted n) := by
  unfold omitted coeff
  exact (contDiff_prod (fun _ _ => (contDiff_id.add contDiff_const).sub contDiff_const)).div_const _

theorem series_smooth (n : ℕ) (c : ℝ) : ContDiff ℝ 2 (Cap.P n c) := by
  unfold Cap.P coeff
  refine ContDiff.sum ?_
  intro j _
  refine ContDiff.mul (ContDiff.div_const ?_ _) contDiff_const
  exact contDiff_prod (fun _ _ => (contDiff_id.add contDiff_const).sub contDiff_const)

/-- Taylor error in the logarithm of the truncated series. The last
argument is the exponent, so deriv differentiates with c held fixed. -/
def remainder (n : ℕ) (c p : ℝ) :=
  Real.log (Cap.P n c p) - (p+n)*Real.log (1+c) + omitted n p*c^(n+1)

def jetOne (n : ℕ) (p c : ℝ) :=
  deriv (Cap.P n c) p / Cap.P n c p - Real.log (1+c) + deriv (omitted n) p*c^(n+1)

def jetTwo (n : ℕ) (p c : ℝ) :=
  -Delta.detAt (Cap.P n c) p / (Cap.P n c p)^2 + deriv (deriv (omitted n)) p*c^(n+1)

theorem first_jet (hc : 0 < Cap.P n c p) :
    deriv (remainder n c) p = jetOne n p c := by
  have hf := ((series_smooth n c).differentiable (by norm_num) p).hasDerivAt.log hc.ne'
  have hg := ((hasDerivAt_id' p).add_const (n:ℝ)).mul_const (Real.log (1+c))
  have hh := ((coeff_smooth n).differentiable (by norm_num) p).hasDerivAt.mul_const (c^(n+1))
  simpa only [remainder,jetOne,one_mul] using ((hf.sub hg).add hh).deriv

theorem second_jet (hc : 0 < Cap.P n c p) :
    deriv (deriv (remainder n c)) p = jetTwo n p c := by
  have hs := (series_smooth n c).differentiable (by norm_num)
  have h2 := ((contDiff_succ_iff_deriv (n:=1)).mp (series_smooth n c)).2.2
  have hq := ((contDiff_succ_iff_deriv (n:=1)).mp (coeff_smooth n)).2.2
  have hd := log_second (f:=Cap.P n c) (Eventually.of_forall hs) (h2.differentiable le_rfl _) hc
  have hg := (hq.differentiable le_rfl p).hasDerivAt.mul_const (c^(n+1))
  have he : deriv (remainder n c) =ᶠ[𝓝 p] fun x =>
      deriv (fun t => Real.log (Cap.P n c t)) x - Real.log (1+c) +
        deriv (omitted n) x * c^(n+1) := by
    filter_upwards [(hs p).continuousAt.eventually (eventually_gt_nhds hc)] with x hx
    rw [first_jet hx,jetOne,((hs x).hasDerivAt.log hx.ne').deriv]
  exact (((hd.sub_const (Real.log (1+c))).add hg).congr_of_eventuallyEq he).deriv

end Planar.JX
