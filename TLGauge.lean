import TLTruncated
import BLUniform

/-! Normalized truncations are admissible densities. This applies to all
compact convex bodies of the required volume, including nonsymmetric ones. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension BL
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
variable {K : Set (Space n)} {z x : Space n}

theorem truncated_regular (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K)
    (ha : a ∈ insert 0 (interval s)) (z : Space n) :
    UpperSemicontinuous (truncated s m a K z) ∧
    ConvexOn ℝ (positive (truncated s m a K z))
      (fun x => Ref.T s (-Real.log (truncated s m a K z x))) := by
  rcases ha with rfl|ha
  · rw [truncated,if_pos rfl]
    refine ⟨usc_cut continuous_const.upperSemicontinuous (shell_compact h z _).isClosed
      (fun _ => hm.le),cost_cut ?_ (shell_convex h one_pos _)⟩
    have he : positive (fun _ : Space n => m) = univ := eq_univ_of_forall fun _ => hm
    rw [he]
    exact convexOn_const _ convex_univ
  rw [truncated,if_neg ha.1.ne']
  exact ⟨usc_cut (TD.usc_gauge hm h h0 z) (shell_compact h z a).isClosed
    (fun x => (TD.bounds hm s K z x).1),cost_cut (TD.cost hm h h0) (shell_convex h ha.1 z)⟩

theorem truncated_law (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (h : PR.Solid K) (h0 : 0 ∈ K) (ha : a ∈ insert 0 (interval s))
    (hv : m * volume.real K * moment n (shape s a) 0 = 1) (z : Space n) :
    Law s (truncated s m a K z) ∧ M (truncated s m a K z) = m ∧
      ProfileOf (truncated s m a K z) (shape s a) := by
  let f := truncated s m a K z
  have he (t : ℝ) (ht : 0 < t) : {x | m * Real.exp (-t) ≤ f x} = shell K z (shape s a t) :=
    Set.ext fun _ => truncated_level hm h h0 ha ht
  have har := shape_arc ha
  obtain ⟨F,_,hm',ht⟩ := normalize hn hs har
  have hv' (t : ℝ) (hp : 0 < t) :
      m * volume.real {x | m * Real.exp (-t) ≤ f x} = (F t)^n := by
    rw [he t hp,shell_vol _ _ (har.pos t hp).le,ht]
    apply (eq_div_iff (mass_pos har hs).ne').mpr
    linear_combination (shape s a t)^n * hv
  obtain ⟨hu,hc⟩ := truncated_regular hm h h0 ha z
  obtain ⟨hi,hg⟩ := PR.layer_mass hm hu.measurable (fun x => (truncated_bounds hm s a K z x).1)
    (fun x => (truncated_bounds hm s a K z x).2) (fun t hp => by
      rw [he t hp]; exact shell_compact h z _) hv' hm'
  have hl : Law s f := ⟨fun x => (truncated_bounds hm s a K z x).1,hi,hg,hu,
    PR.shape_of_cost hc⟩
  have hM : M f = m := (truncated_peak hm s a h h0 z).2
  refine ⟨hl,hM,?_⟩
  intro t hp
  rw [level,hM,← ht]
  exact hv' t hp

theorem normalized_ball (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a ∈ insert 0 (interval s)) :
    ∃ r : ℝ, 0 < r ∧ PR.Solid (Metric.closedBall (0 : Space n) r) ∧
      m * volume.real (Metric.closedBall (0 : Space n) r) * moment n (shape s a) 0 = 1 := by
  have hp := mass_pos (shape_arc ha) hs
  obtain ⟨r,hr,hv⟩ := PR.scale_exists hn (mul_pos hm hp)
  have he := hv 1 one_pos
  rw [mul_one,one_pow,mul_right_comm] at he
  exact ⟨r,hr,⟨isCompact_closedBall _ _,convex_closedBall _ _,ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Space n) hr).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne⟩,he⟩

end Planar.TL
