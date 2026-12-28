import ICWContact
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

/-- Choose a subsequence so that even a prescribed, arbitrarily fast
tolerance is eventually met almost everywhere. -/
theorem select {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {P : ℕ → Prop}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (he : ∀ j, 0<ε j) (hP : ∀ᶠ j in atTop, P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, P (φ j)) ∧
      ∀ᵐ x ∂μ, ∀ᶠ j in atTop, |f (φ j) x-g x| < ε j := by
  have h := tendstoInMeasure_of_tendsto_ae hf ht
  obtain ⟨e,he',hs⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1:ℝ≥0∞)≠0) ℕ
  let bad := fun j k => {x | ε j ≤ dist (f k x) (g x)}
  have hb (j) : ∀ᶠ k in atTop, P k ∧ μ (bad j k) < e j :=
    hP.and ((h _ (he j)).eventually_lt_const (ENNReal.coe_pos.mpr (he' j)))
  choose N hN using fun j => eventually_atTop.mp (hb j)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j k => max (N (j+1)) (k+1))
  have hm : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_right (N (j+1)) _)
  have hu (j) : N j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hB := ae_eventually_not_mem (μ:=μ) (s:=fun j => bad j (φ j))
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => (hN j _ (hu j)).2.le)
      (hs.trans_le (le_top : (1:ℝ≥0∞)≤⊤))).ne
  refine ⟨φ,hm,fun j => (hN j _ (hu j)).1,?_⟩
  filter_upwards [hB] with x hx
  filter_upwards [hx] with j hj
  rw [← Real.dist_eq]
  exact lt_of_not_ge hj

theorem accuracy [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (ha : ∀ j, PR.Solid (S j)) (hS : Near K S) (p : Space n) (he : ∀ j, 0<ε j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, 0∈interior (S (φ j))) ∧
      ∀ᵐ ω ∂σ n, ∀ᶠ j in atTop, |nu (S (φ j)) 0 ω p-nu K 0 ω p| < ε j := by
  have hc := (ContinuousLinearMap.apply ℝ ℝ p).continuous
  have ht : ∀ᵐ ω ∂σ n, Tendsto (fun j => nu (S j) 0 ω p) atTop (𝓝 (nu K 0 ω p)) := by
    filter_upwards [(hS.normals hk ha hi).1] with ω hω
    exact (hc.tendsto _).comp hω
  have h₀ : ∀ᶠ j in atTop, 0∈interior (S j) :=
    (MD.inside hk.compact hk.nonempty ha hS isCompact_singleton (singleton_subset_iff.mpr hi)).mono
      fun _ hj => hj (mem_singleton 0)
  exact select (f:=fun j ω => nu (S j) 0 ω p) (g:=fun ω => nu K 0 ω p)
    (fun j => (hc.measurable.comp_aemeasurable (nu_meas (S j) 0)).aestronglyMeasurable) ht he h₀

end Planar.BDN
