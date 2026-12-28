import OVRadial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}

variable [Nontrivial (Space n)]

theorem uniform_loss (hx : PR.Solid K) (hz : 0∈interior K)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hU : Near K U) (hV : Near K V) (hL : Near K L) :
    ∀ ε>0, ∀ᶠ j in atTop, ∀ x : Space n, x≠0 →
      |OP.loss (U j) (V j) (L j) x|≤ε := by
  intro ε he
  filter_upwards [hp, small hx hz hp hU hV hL he] with j h hs
  have hm : ∀ᵐ x : Space n, |OP.loss (U j) (V j) (L j) x| ≤ ε := by
    apply OP.through
    filter_upwards [hs,sphere_touch h.c h.c0] with ω hω ht t ht'
    rw [loss_hom _ _ _ _ ht',abs_of_nonneg (loss_pos h ht)]
    exact hω
  intro x hne
  have hg {W : Set (Space n)} (hw : PR.Solid W) (hw₀ : 0∈interior W) :
      ContinuousAt (gauge W) x :=
    (continuous_gauge hw.convex (mem_interior_iff_mem_nhds.mp hw₀)).continuousAt
  have hc : ContinuousAt (fun x => |OP.loss (U j) (V j) (L j) x|) x :=
    (continuousAt_const.sub ((((hg h.a h.a0).inv₀ (gauge_good h.a h.a0 hne).ne').add
      ((hg h.b h.b0).inv₀ (gauge_good h.b h.b0 hne).ne')).mul (hg h.c h.c0))).abs
  by_contra hn
  have H := hc.eventually (eventually_gt_nhds (not_le.mp hn))
  rw [ae_iff] at hm
  exact (Measure.measure_pos_of_mem_nhds volume (show
    {z | ¬ |OP.loss (U j) (V j) (L j) z| ≤ ε} ∈ 𝓝 x from
      H.mono fun _ h => not_le.mpr h)).ne' hm

def supportSpeed (A B C : Set (Space n)) (d : ℝ) (ω : Dir n) :=
  (supVal B (nu C 0 ω)-supVal A (nu C 0 ω))/d

/-- The two speeds themselves approach one another in mean square. -/
theorem speed_gap_limit (hx : PR.Solid K) (hz : 0∈interior K)
    (hS : Near K U) (hT : Near K V) (hC : Near K L)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j)) (hd : ∀ j, 0<δ j)
    (hb : ∃ M>0, ∀ᶠ j in atTop, budget (U j) (V j) (L j)≤M*(δ j/2)^2) :
    Tendsto (fun j => ∫ ω, |supportSpeed (U j) (V j) (L j) (δ j) ω -
      radial (U j) (V j) (L j) (δ j) ω|^2 ∂σ n) atTop (𝓝 0) := by
  obtain ⟨M,hM,hi⟩ := hb
  refine transfer (X:=fun _ => 0) hd (fun _ => integral_nonneg fun _ => sq_nonneg _) hM hi ?_
    tendsto_const_nhds
  intro ε he
  filter_upwards [hp,small hx hz hp hS hT hC he] with j h hl
  rw [mul_zero,zero_add,budget,← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
    (sq_nonneg _)) ((sphere_loss h).const_mul (2*ε)) ?_
  filter_upwards [sphere_touch h.c h.c0,hl] with ω hω hε
  have h₁ := (le_div_iff₀ (hd j)).mp (radial_gap h (hd j) hω)
  have h₂ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hd j).le) h₁ 2
  rw [mul_pow] at h₂
  have hl₀ := loss_pos h hω
  change (δ j)^2 * |(supVal (V j) (nu (L j) 0 ω)-supVal (U j) (nu (L j) 0 ω))/δ j-
    radial (U j) (V j) (L j) (δ j) ω|^2 ≤ 2*ε*OP.loss (U j) (V j) (L j) ω.1
  linarith only [h₂,mul_le_mul_of_nonneg_right hε hl₀,mul_nonneg he.le hl₀]

end Planar.OV
