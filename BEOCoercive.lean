import BEOInt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

theorem stationary (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K) :
    QC.Motion K (fun _ => K) (fun _ => K) OQ.shrink 0 := by
  refine ⟨hn,hk,hi,fun _ => hk,fun _ => hk,constant_near _,constant_near _,
    fun j => (shrink_in j).1,shrink_lim,MemLp.zero,?_,?_⟩ <;> simp [error,OQ.loss]

theorem zero_ball [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (hC : NullMeasurableSet C (σ n)) (L : ℝ) :
    ∃ R>0, ∀ z : ℝ × Space n, fit s c K 0 C z.1 z.2 ≤ L → ‖z‖ < R := by
  by_contra! h
  choose Z hz hz' using fun j : ℕ => h ((j:ℝ)+1) (by positivity)
  have hh (j) : QC.cost K 0 (Z j).1 (Z j).2 ≤ L/low n s c :=
    (le_div_iff₀ (prices hn hs hc).1).mpr
      ((fit_lower hn hs hc hk hi (integrable_zero ..) hC _ _).trans (hz j))
  obtain ⟨φ,b,x,hφ,hb,hx,_⟩ := YJ.cost_compact (stationary (by omega) hk hi)
    (fun j => (Z j).1) (fun j => (Z j).2) hh
  have ht : Tendsto (fun j => Z (φ j)) atTop (𝓝 (b,x)) := hb.prodMk_nhds hx
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hφ.tendsto_atTop
  obtain ⟨j,h₁,h₂⟩ := ((ht.norm.eventually_lt_const (lt_add_one _)).and
    (hl.eventually (eventually_ge_atTop ‖(b,x)‖))).exists
  exact not_lt_of_ge ((add_le_add_right h₂ 1).trans (hz' (φ j))) h₁

theorem fee_hom (n : ℕ) (s c : ℝ) (P : Prop) (r : ℝ) (hd : 0≤d) :
    fee n s c P (d*r) = d * fee n s c P r := by
  have he (x : ℝ) : max (d*x) 0=d*max x 0 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd h),mul_zero]
    rw [max_eq_left h,max_eq_left (mul_nonneg hd h)]
  unfold fee
  split <;> simp only [BBX.ordinary,BBX.contact,←mul_neg,he,mul_assoc,mul_add]

theorem zero_hom (s c : ℝ) (K : Set (Space n)) (C : Set (Dir n))
    (z : ℝ × Space n) (hd : 0≤d) :
    fit s c K 0 C (d • z).1 (d • z).2=d*fit s c K 0 C z.1 z.2 := by
  rw [fit,fit,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [←fee_hom _ _ _ _ _ hd]
  congr 1
  simp only [YJ.residual,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,Pi.zero_apply]
  ring

theorem fit_continuous (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (hC : NullMeasurableSet C (σ n)) :
    Continuous (fun z : ℝ × Space n => fit s c K F C z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := ‖z‖+1
  obtain ⟨L,hL⟩ := ICW.move_bound hk hi R
  have ht : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ R :=
    ((continuous_norm.tendsto z).eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hw := ICX.mul_continuous hf (ICX.radial_cont hk hi)
  have hp := prices hn hs hc
  unfold ContinuousAt fit
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => (|power K ω*F ω|+L)*cap n s c)
    (Eventually.of_forall fun w => (fee_int hC (residual_int hk hi hf w.1 w.2) s c).1)
    ?_ ((hw.abs.add (integrable_const _)).mul_const _) ?_
  · filter_upwards [ht] with w hw'
    filter_upwards [hL] with ω hω
    rw [Real.norm_eq_abs]
    apply (fee_bound hn hs hc _ _).trans
    apply mul_le_mul_of_nonneg_right _ (hp.1.le.trans hp.2)
    rw [YJ.residual,mul_sub]
    exact (abs_sub ..).trans (add_le_add le_rfl
      (hω _ _ ((norm_snd_le _).trans hw') ((norm_fst_le _).trans hw')))
  filter_upwards with ω
  have h : Continuous (fun w : ℝ × Space n =>
      fee n s c (ω∈C) (YJ.residual K F w.1 w.2 ω)) := by
    by_cases hω : ω∈C <;> simp only [fee,hω,if_true,if_false,BBX.contact,
      BBX.ordinary,YJ.residual] <;> fun_prop
  exact h.tendsto z

end Planar.BEO
