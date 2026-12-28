import IBFResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBG
open Dimension NP NJ IBF
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}
variable {ε δ : ℝ}

/-- The marked point p can lie on the boundary of K. -/
def fat (K : Set (Space n)) (p : Space n) (ε : ℝ) :=
  NJ.center (K + closedBall 0 ε) p

def smooth (K : Set (Space n)) (p : Space n) (ε : ℝ) :=
  gauge (fat K p ε)

theorem fat_mem (hp : p∈K) (he : 0<ε) : fat K p ε ∈ 𝓝 (0 : Space n) := by
  refine mem_of_superset (closedBall_mem_nhds _ he) (fun y hy => ?_)
  exact ⟨p,hp,y,hy,rfl⟩

theorem fat_convex (hk : PR.Solid K) (p : Space n) (ε : ℝ) :
    Convex ℝ (fat K p ε) :=
  (hk.convex.add (convex_closedBall _ _)).translate_preimage_right p

theorem fat_closed (hk : PR.Solid K) (p : Space n) (ε : ℝ) :
    IsClosed (fat K p ε) :=
  (hk.compact.add (isCompact_closedBall _ _)).isClosed.preimage
    (continuous_const.add continuous_id')

theorem smooth_lipschitz (hk : PR.Solid K) (hp : p∈K) (he : 0<ε) :
    ∃ L, LipschitzWith L (smooth K p ε) :=
  (fat_convex hk p ε).lipschitz_gauge (fat_mem hp he)

theorem smooth_data (hk : PR.Solid K) (hp : p∈K) (he : 0<ε) :
    Continuous (smooth K p ε) ∧ (∀ y, 0 ≤ smooth K p ε y) ∧
    ConvexOn ℝ univ (smooth K p ε) ∧ smooth K p ε 0=0 := by
  have hf := fat_convex hk p ε
  have hm := fat_mem hp he
  unfold smooth
  refine ⟨continuous_gauge hf hm,fun y => gauge_nonneg y,⟨convex_univ,?_⟩,gauge_zero⟩
  intro x _ y _ a b ha hb _
  exact (gauge_add_le hf (absorbent_nhds_zero hm) _ _).trans_eq (by
    rw [gauge_smul_of_nonneg ha,gauge_smul_of_nonneg hb])

theorem smooth_mono (hp : p∈K) (he : 0<ε) (hed : ε≤δ) (y : Space n) :
    smooth K p δ y ≤ smooth K p ε y := by
  apply gauge_mono (absorbent_nhds_zero (fat_mem hp he))
  rintro x ⟨u,hu,v,hv,h⟩
  exact ⟨u,hu,v,closedBall_subset_closedBall hed hv,h⟩

theorem smooth_bound (hk : PR.Solid K) (hx : x∈K) (p : Space n) (he : 0≤ε) :
    smooth K p ε (x-p) ≤ gauge (NJ.center K p) (x-p) := by
  obtain ⟨ha,hy⟩ := gauge_cut hk hx p
  apply gauge_le_of_mem ha.1
  obtain ⟨y,hy,h⟩ := cut_iff.mp hy
  exact ⟨y,⟨_,hy,0,mem_closedBall_self he,add_zero _⟩,h⟩

private theorem outside (hk : PR.Solid K) (hx : x∉K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), x ∉ K + closedBall 0 ε := by
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hk.compact.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with ε hε
  rintro ⟨u,hu,v,hv,h⟩
  have hb : u ∈ ball x d := by
    rw [mem_ball,← h,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt hε
  exact hd' hb hu

theorem smooth_lower (hk : PR.Solid K) (hp : p∈K) (ha : 0<a)
    (h : a < gauge (NJ.center K p) (x-p)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), a < smooth K p ε (x-p) := by
  have hx : p + a⁻¹ • (x-p) ∉ K := by
    intro hx
    exact (not_le_of_gt h) (gauge_le_of_mem ha.le
      ⟨_,hx,smul_inv_smul₀ ha.ne' _⟩)
  filter_upwards [outside hk hx,self_mem_nhdsWithin] with ε hε he
  apply lt_of_not_ge
  intro h'
  apply hε
  change a⁻¹ • (x-p) ∈ fat K p ε
  rw [← (fat_closed hk p ε).closure_eq, ← gauge_le_one_iff_mem_closure
    (fat_convex hk p ε) (fat_mem hp he),gauge_smul_of_nonneg (inv_nonneg.mpr ha.le),
    smul_eq_mul,inv_mul_eq_div,div_le_one ha]
  exact h'

theorem smooth_limit (hk : PR.Solid K) (hp : p∈K) (hx : x∈K) :
    Tendsto (fun ε => smooth K p ε (x-p)) (𝓝[>] (0:ℝ))
      (𝓝 (gauge (NJ.center K p) (x-p))) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hb' | hb'
    · exact Eventually.of_forall fun _ => hb'.trans_le (gauge_nonneg _)
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    exact (smooth_lower hk hp (hb'.trans_lt ha) ha').mono fun _ h => ha.trans h
  intro b hb
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (smooth_bound hk hx p (le_of_lt he)).trans_lt hb
end Planar.IBG
