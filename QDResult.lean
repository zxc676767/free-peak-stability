import QDBound
import OQObserve
import NJWindow

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QD
open Dimension HG BL
variable {n : ℕ} {K : Set (Space n)} {H : ℕ → Set (Space n)}
  {d k : ℕ → ℝ} {Z : ℕ → Space n} {B : ℝ}

private theorem uniform (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : ∀ j, PR.Solid (H j)) (hH : OQ.Near K H) :
    ∃ V>0, ∃ R>0, ∀ᶠ j in atTop, 0∈H j ∧ V≤volume.real (H j) ∧ H j⊆closedBall 0 R := by
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  obtain ⟨L,hL⟩ := hk.compact.isBounded.subset_closedBall 0
  have ho := hL.trans (closedBall_subset_ball (lt_add_of_le_of_pos (le_abs_self L) zero_lt_one))
  have hd : Disjoint (ball (0:Space n) (|L|+1))ᶜ K :=
    Set.disjoint_left.mpr fun _ hx hy => hx (ho hy)
  refine ⟨NJ.mass n r,NJ.mass_pos n hr,|L|+1,by positivity,?_⟩
  filter_upwards [MD.inside hk.compact hk.nonempty hh hH (isCompact_closedBall _ _) hi,
    MD.outside hk.compact hk.nonempty hh hH isOpen_ball.isClosed_compl hd] with j hj hj'
  have hs := hj.trans interior_subset
  refine ⟨hs (mem_closedBall_self hr.le),
    measureReal_mono hs (hh j).compact.measure_lt_top.ne,fun x hx => ball_subset_closedBall ?_⟩
  by_contra h
  exact Set.disjoint_left.mp hj' h hx

/-- An O(d) symmetric-difference bound confines both the relative dilation
and the translation to a bounded set after division by the same scale. -/
theorem compact (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : ∀ j, PR.Solid (H j)) (hH : OQ.Near K H)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hκ : ∀ j, 0<k j)
    (hB : ∀ᶠ j in atTop, delta (H j) (shell (H j) (Z j) (k j))/d j ≤ B) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun j => (k (p j)-1)/d (p j)) atTop (𝓝 β) ∧
      Tendsto (fun j => (d (p j))⁻¹ • Z (p j)) atTop (𝓝 x) := by
  obtain ⟨V,hv,R,hR,ha⟩ := uniform hk hz hh hH
  let f := fun j => ((k j-1)/d j,(d j)⁻¹ • Z j)
  let D := closedBall (0:ℝ) (B/V) ×ˢ closedBall (0:Space n) (8*R*B/V)
  have hc : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have ht := hd'.const_mul B
  rw [mul_zero] at ht
  have he : ∀ᶠ j in atTop, f j ∈ D := by
    filter_upwards [ha,hB,ht.eventually_lt_const (show 0<V/4 by positivity)] with j hj hb he
    have hu := bounds hn (hh j) hj.1 hv hj.2.1 hR hj.2.2 (hκ j) (hd j) hb he.le
    simpa only [D,f,mem_prod,mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hu
  obtain ⟨⟨β,x⟩,_,p,hp,hlim⟩ := hc.tendsto_subseq' he.frequently
  exact ⟨p,β,x,hp,(continuous_fst.tendsto _).comp hlim,(continuous_snd.tendsto _).comp hlim⟩

end Planar.QD
