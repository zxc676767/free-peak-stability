import ORResult
import ORExcess
import OPMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}



def average (C : Set (Space n)) (F : Dir n → ℝ) := ∫ ω, power C ω*F ω ∂σ n

theorem bound_power (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (h : Near K U) (hz : ∀ᶠ j in atTop, 0∈interior (U j)) :
    ∃ M>0, ∀ᶠ j in atTop, ∀ ω : Dir n, power (U j) ω≤M := by
  obtain ⟨R,hR⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨(|R|+1)^n,by positivity,?_⟩
  filter_upwards [hz,Tendsto.eventually_lt_const zero_lt_one h] with j hj hj' ω
  have ht := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hu j).nonempty
    hk.compact.isBounded (hu j).compact.isBounded
  have hr := ray (hu j) hj (dir_nz ω)
  obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hr.2 hj' ht
  apply pow_le_pow_left₀ hr.1.le
  have hh := dist_triangle (reach (U j) ω.1 • ω.1) x 0
  rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.1.le,
    norm_eq_of_mem_sphere,mul_one] at hh
  rw [dist_comm] at hd
  exact hh.trans ((add_le_add hd.le ((hR x hx).trans (le_abs_self _))).trans_eq (add_comm ..))

theorem power_times (hc : PR.Solid C) (hz : 0∈interior C) (hf : MemLp F 2 (σ n))
    (hm : ∀ ω, power C ω≤M) :
    Integrable (fun ω => power C ω*F ω) (σ n) := by
  have hm' : Continuous (power C) :=
    (((continuous_gauge hc.convex (mem_interior_iff_mem_nhds.mp hz)).comp
      continuous_subtype_val).inv₀ (fun ω => (gauge_good hc hz (dir_nz ω)).ne')).pow n
  refine ((hf.integrable (by norm_num)).norm.const_mul M).mono'
    (hm'.aestronglyMeasurable.mul hf.1) ?_
  filter_upwards with ω
  rw [norm_mul,OP.power,Real.norm_of_nonneg (pow_nonneg (ray hc hz (dir_nz ω)).1.le n)]
  exact mul_le_mul_of_nonneg_right (hm ω) (norm_nonneg _)

theorem average_limit [Nontrivial (Space n)] (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (h : Near K U) (h₀ : 0∈interior K) (hz : ∀ᶠ j in atTop, 0∈interior (U j))
    (hf : MemLp F 2 (σ n)) :
    Tendsto (fun j => average (U j) F) atTop (𝓝 (average K F)) := by
  obtain ⟨M,hM,hm⟩ := bound_power hk hu h hz
  have hh : ∀ᵐ ω ∂σ n, ∀ j, 0∈interior (U j) →
      Touch (U j) ω.1 (nu (U j) 0 ω) := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : 0∈interior (U j)
    · exact (sphere_touch (hu j) hj).mono fun _ hω _ => hω
    exact Eventually.of_forall fun _ h => (hj h).elim
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => M*‖F ω‖)
    ((hz.and hm).mono fun j hj => (power_times (hu j) hj.1 hf hj.2).1) ?_
    ((hf.integrable (by norm_num)).norm.const_mul M) ?_
  · filter_upwards [hz,hm] with j hj hj'
    filter_upwards with ω
    rw [norm_mul,OP.power,Real.norm_of_nonneg (pow_nonneg (ray (hu j) hj (dir_nz ω)).1.le n)]
    exact mul_le_mul_of_nonneg_right (hj' ω) (norm_nonneg _)
  filter_upwards [(h.normals hk hu h₀).1,sphere_touch hk h₀,hh] with ω h₁ h₂ h₃
  have hg : Tendsto (fun j => gauge (U j) ω.1) atTop (𝓝 (gauge K ω.1)) := by
    rw [←h₂.eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ ω.1).continuous.tendsto _).comp h₁).congr'
      (hz.mono fun j hj => (h₃ j hj).eq)
  exact ((hg.inv₀ (gauge_good hk h₀ (dir_nz ω)).ne').pow n).mul_const (F ω)

end Planar.OR
