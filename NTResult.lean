import NTGauge
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NT
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}


/-- The infimum defining the free-peak distance is unchanged when the
comparison gauge is required to come from a polytope. Its peak is
determined by normalization and its vertex is unrestricted. -/
theorem restrict_gauges (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) :
    FP.dist s f = sInf {v | ∃ p : Space n, ∃ C : Set (Space n),
      PR.Solid C ∧ 0∈C ∧ poly C ∧ BL.tv f (TD.gauge s (NL.gaugePeak s C) C p) = v} := by
  let S := {v : ℝ | ∃ p : Space n, ∃ C : Set (Space n),
      PR.Solid C ∧ 0∈C ∧ poly C ∧ BL.tv f (model s C p) = v}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact FP.tv_nonneg ..
  change FP.dist s f = sInf S
  apply le_antisymm
  · obtain ⟨p,C,_,hc,h₀,_⟩ := TD.attained hf hn hs
    obtain ⟨U,hu,_⟩ := poly_model_approx hn hs hc h₀ p
    refine le_csInf ⟨_,p,U 0,(hu 0).1,(hu 0).2.1,(hu 0).2.2,rfl⟩ ?_
    rintro _ ⟨q,D,hd,hz,_,rfl⟩
    obtain ⟨hg,_,he⟩ := model_law hn hs hd hz q
    exact FP.upper hg he
  apply FP.lower hf hn hs
  intro g hg he
  obtain ⟨p,C,hc,h₀,hm,hg'⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,he⟩
  have hm' : M g = gaugePeak s C := by
    rw [mul_assoc] at hm
    exact eq_inv_of_mul_eq_one_left hm
  rw [hm'] at hg'
  obtain ⟨U,hu,ht⟩ := poly_model_approx hn hs hc h₀ p
  have hv := ht.const_add (BL.tv f g)
  rw [add_zero] at hv
  refine ge_of_tendsto hv (Eventually.of_forall fun j => ?_)
  obtain ⟨hk,hz,hp⟩ := hu j
  have hj := (model_law hn hs hk hz p).1
  have hi : BL.tv g (model s (U j) p) = BL.tv (model s C p) (model s (U j) p) :=
    congrArg (fun q => BL.tv q (model s (U j) p)) hg'
  have hh := FL.triangle hf hg hj
  rw [hi] at hh
  exact (csInf_le hb ⟨p,U j,hk,hz,hp,rfl⟩).trans hh

/-- Purely geometric form for an admissible pair of levels. -/
theorem restrict_geom (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) :
    NL.objective s u v A B = sInf {q | ∃ p : Space n, ∃ C : Set (Space n),
      PR.Solid C ∧ 0∈C ∧ poly C ∧ geomCost s u v (peak s u v A B) A B C p = q} := by
  rw [← h.geom_dist hn hs hu hv,restrict_gauges hn hs (h.recovery hn hs hu hv).1]
  apply congrArg sInf
  ext q
  constructor
  · rintro ⟨p,C,hc,hz,hp,hq⟩
    exact ⟨p,C,hc,hz,hp,(h.geom_tv hn hs hu hv hc hz p).symm.trans hq⟩
  rintro ⟨p,C,hc,hz,hp,hq⟩
  exact ⟨p,C,hc,hz,hp,(h.geom_tv hn hs hu hv hc hz p).trans hq⟩

end Planar.NT
