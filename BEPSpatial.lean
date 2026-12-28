import BEOResult
import BCMResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

def game (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n))
    (c : ℝ) (z : ℝ × Space n) := fit s c K F C z.1 z.2

theorem fee_add (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (P : Prop) (u v : ℝ) :
    fee n s c P (u+v) ≤ fee n s c P u+fee n s c P v := by
  have he (a b : ℝ) : max (a+b) 0 ≤ max a 0+max b 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hp := YH.price_pos (by omega) hs (YJ.flip hc)
  have hq := YH.price_pos (by omega) hs hc
  have hz := hq.trans (IDE.premium hn hs hc)
  unfold fee
  split <;> simp only [BBX.contact,BBX.ordinary,neg_add] <;>
    linarith only [mul_le_mul_of_nonneg_right (he u v) hp.le,
      mul_le_mul_of_nonneg_right (he (-u) (-v)) hz.le,
      mul_le_mul_of_nonneg_right (he (-u) (-v)) hq.le]

theorem spatial (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (hC : NullMeasurableSet C (σ n)) :
    ConvexOn ℝ univ (game s K F C c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hI (z : ℝ × Space n) := fee_int hC (residual_int hk hi hf z.1 z.2) s c
  rw [smul_eq_mul,smul_eq_mul]
  unfold game fit
  rw [←integral_const_mul,←integral_const_mul,←integral_add ((hI x).const_mul a) ((hI y).const_mul b)]
  apply integral_mono (hI _) (((hI x).const_mul a).add ((hI y).const_mul b))
  intro ω
  have he : YJ.residual K F (a • x+b • y).1 (a • x+b • y).2 ω =
      a*YJ.residual K F x.1 x.2 ω+b*YJ.residual K F y.1 y.2 ω := by
    simp only [YJ.residual,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      map_add,map_smul,smul_eq_mul]
    linear_combination -power K ω * F ω * hab
  dsimp only [Pi.add_apply]
  rw [he,←fee_hom _ _ _ _ _ ha,←fee_hom _ _ _ _ _ hb]
  exact fee_add hn hs hc _ _ _

theorem compact [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Integrable F (σ n)) (hC : NullMeasurableSet C (σ n)) (L : ℝ) :
    IsCompact (BCM.low univ (game s K F C) L c) := by
  obtain ⟨H,_,hw⟩ := OR.bound_power hk (fun _ => hk) (OQ.constant_near K)
    (Eventually.of_forall fun _ => hi)
  obtain ⟨_,hw'⟩ := hw.exists
  obtain ⟨R,_,hr⟩ := zero_ball hn hs hc hk hi hC
    (L+H*(∫ ω, |F ω| ∂σ n)*cap n s c)
  refine (isCompact_closedBall (0:ℝ × Space n) R).of_isClosed_subset
    (isClosed_univ.inter (isClosed_le (fit_continuous hn hs hc hk hi hf hC) continuous_const)) ?_
  rintro z ⟨_,hz⟩
  rw [mem_closedBall,dist_zero_right]
  apply le_of_lt
  apply hr
  have hu := fit_lip hn hs hc hk hi hf (show Integrable (0:Dir n → ℝ) (σ n) from
    integrable_zero ..) hC hw' z.1 z.2
  simp only [Pi.zero_apply,sub_zero] at hu
  unfold game at hz
  linarith only [hz,(abs_le.mp hu).1]

end Planar.BEP
