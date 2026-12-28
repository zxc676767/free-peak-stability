import OPCouple
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}


variable {S : Set (Space n)} {A B C : ℕ → Set (Space n)} {P : ℕ → Dual n} {M : ℝ}

theorem Touch.global {A' B' C' : Set (Space n)} (h : Pair A' B' C') (hp : Touch C' x p) (y : Space n) :
    p y ≤ gauge C' y := by
  by_cases hy : y=0
  · simp [hy]
  exact hp.max h.c h.c0 hy

theorem flat_unique (hx : x∈interior S) (hp : ∀ y∈S, q y ≤ p y)
    (he : q x = p x) : q=p := by
  have hu (y : Space n) : q y ≤ p y := by
    have ht : Tendsto (fun t : ℝ => x+t • y) (𝓝[>] 0) (𝓝 x) := by
      simpa using ((continuous_const.add (continuous_id'.smul continuous_const) :
        Continuous (fun t : ℝ => x+t • y)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    obtain ⟨t,ht',hs⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)).and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    have hh := hp _ hs
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he] at hh
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hh) ht'
  ext y
  exact le_antisymm (hu y) (by simpa using hu (-y))

theorem flat_point (hx : x∈interior S)
    (hp : ∀ j, Pair (A j) (B j) (C j)) (ht : ∀ j, Touch (C j) x (P j))
    (hb : ∀ j, ‖P j‖≤M) (hg : ∀ y∈S, Tendsto (fun j => gauge (C j) y) atTop (𝓝 (p y))) :
    Tendsto P atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hh
  have hh' : ∃ᶠ j in atTop, P j ∈ closedBall 0 M \ ball p ε := by
    apply (not_eventually.mp hh).mono
    intro j hj
    exact ⟨by rw [mem_closedBall,dist_zero_right];exact hb j,hj⟩
  obtain ⟨q,hq,φ,hφ,hu⟩ := ((isCompact_closedBall _ _).diff isOpen_ball).tendsto_subseq' hh'
  have he (y : Space n) : Tendsto (fun j => P (φ j) y) atTop (𝓝 (q y)) :=
    ((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto q).comp hu
  have he' : q=p := by
    refine flat_unique hx (fun y hy => ?_) ?_
    · exact le_of_tendsto_of_tendsto (he y) ((hg y hy).comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j => Touch.global (hp _) (ht (φ j)) y)
    exact tendsto_nhds_unique (he x)
      (((hg x (interior_subset hx)).comp hφ.tendsto_atTop).congr'
        (Eventually.of_forall fun j => (ht (φ j)).eq.symm))
  exact hq.2 (he'.symm ▸ mem_ball_self hε)

end Planar.OP
