import LQGeometry

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

def cutoff (n : ℕ) (r : ℝ) :=
  volume.real (ball (0:Space n) (r/8)) * (r/8)

theorem cutoff_pos (n : ℕ) (hr : 0<r) : 0 < cutoff n r := by
  have h : 0<r/8 := by positivity
  exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ h).ne'
    measure_ball_lt_top.ne) h

theorem core (ha : IsCompact A) (ca : Convex ℝ A) (hn : A.Nonempty)
    (hc : IsCompact C) (hr : 0<r) (hB : ball (0:Space n) r ⊆ C)
    (he : (∫ x in C, infDist x A) < cutoff n r) :
    closedBall (0:Space n) (r/4) ⊆ A := by
  intro x hx
  by_contra h
  obtain ⟨y,hy,hg⟩ := deeper ha ca hn (show 0<r/4 by positivity) h
  have hb : ball y (r/8) ⊆ C := by
    intro z hz
    have hu := mem_ball.mp hz
    apply hB
    rw [mem_ball]
    linarith only [hu,hy,mem_closedBall.mp hx,hr,dist_triangle z y 0,dist_triangle y x 0]
  have hm : volume.real (ball y (r/8))=volume.real (ball (0:Space n) (r/8)) := by
    rw [← PR.vol_translate (ball (0:Space n) (r/8)) y]
    congr 1
    ext z
    constructor
    · intro hz
      exact ⟨z-y,by simpa only [mem_ball,dist_zero_right,← dist_eq_norm] using hz,add_sub_cancel _ _⟩
    rintro ⟨z,hz,rfl⟩
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz

  have hi : IntegrableOn (fun x => infDist x A) C :=
    (continuous_infDist_pt A).continuousOn.integrableOn_compact hc
  have ht := setIntegral_mono_set hi (Eventually.of_forall fun _ => infDist_nonneg)
    (Eventually.of_forall hb)
  have hl : (∫ _ in ball y (r/8), r/8) ≤ ∫ x in ball y (r/8), infDist x A := by
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_ball_lt_top))
      (hi.mono_set hb) measurableSet_ball ?_
    intro z hz
    have hz' := mem_ball.mp hz
    have hh := infDist_le_infDist_add_dist (s:=A) (x:=y) (y:=z)
    rw [dist_comm] at hh
    linarith only [hg,hh,hz']
  rw [setIntegral_const,smul_eq_mul,hm] at hl
  exact (not_le.mpr he) (hl.trans ht)

end Planar.LQ
