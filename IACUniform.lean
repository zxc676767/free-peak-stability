import IACFit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

theorem eventual_control (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (ht : Tendsto d atTop (𝓝 0)) (hc : Continuous D) :
    ∃ A>0, ∀ᶠ j in atTop, 0∈interior (S j) ∧ d j*A<1/2 ∧
      ∀ p∈bodyPolar (S j), |D p|≤A := by
  obtain ⟨r,hr,hb⟩ := PC.inner hk hi hs hS
  have h₀ : (0:Space n)∈interior (closedBall 0 r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  obtain ⟨R,hR⟩ := (bodyPolar_compact h₀).exists_bound_of_continuousOn hc.continuousOn
  let A := |R|+1
  have hl := ht.mul_const A
  rw [zero_mul] at hl
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [hb,hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hj hj'
  refine ⟨hj.1,hj',fun p hp => ?_⟩
  rw [←Real.norm_eq_abs]
  exact (hR p (fun _ hx => hp _ (hj.2 hx))).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem marked_limit (hk : PR.Solid K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hZ : Tendsto Z atTop (𝓝 x)) (hm : ∀ᶠ j in atTop, Z j∈S j) :
    x∈K := by
  rw [←hk.compact.isClosed.closure_eq]
  refine Metric.mem_closure_iff.mpr fun e he => ?_
  obtain ⟨j,hj,hj',hj''⟩ := (hm.and ((Metric.tendsto_nhds.mp hZ _ (half_pos he)).and
    (Tendsto.eventually_lt_const (half_pos he) hS))).exists
  have hd := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hs j).nonempty
      hk.compact.isBounded (hs j).compact.isBounded
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hj hj'' hd
  exact ⟨y,hy,by linarith only [dist_triangle x (Z j) y,dist_comm x (Z j),dist_comm y (Z j),hj',hxy]⟩

/-- Boundary adjoinment with no smallness or uniform compactness
assumptions on the sequence beyond Hausdorff convergence. -/
theorem cut_limit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (field (S j) D) ω ∂σ n)
      atTop (𝓝 0)) :
    Tendsto (fun j => volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j) atTop (𝓝 0) := by
  obtain ⟨A,ha,hl⟩ := eventual_control hk hi hs hS ht hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have h := fun i => hN (l i) (Nat.le_add_left _ _)
  rw [← tendsto_add_atTop_iff_nat N]
  exact cut_fit (S:=S ∘ l) (d:=d ∘ l) (Z:=Z ∘ l) hn hk hi (fun j => hs _)
    (fun j => (h j).1) ((show Tendsto _ _ _ from hS).comp hm.tendsto_atTop) (fun j => hd _)
    (ht.comp hm.tendsto_atTop) hx (hZ.comp hm.tendsto_atTop) ha (fun j => (h j).2.1)
    hc (fun j => (h j).2.2) (hv.comp hm.tendsto_atTop)

end Planar.IAC
