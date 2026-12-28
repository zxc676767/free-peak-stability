import OPMonotone
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}
  {P : Space n → Dual n}


theorem finite_max (h : Measurable P) {A : Set (Space n)} (hf : A.Finite)
    (ha : A.Nonempty) :
    ∃ Y : Space n → Space n, Measurable Y ∧ (∀ x, Y x∈A) ∧ ∀ x y, y∈A → P x y ≤ P x (Y x) := by
  induction A, hf using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ha).elim
  | @insert y A hy _ ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · subst A
      exact ⟨fun _ => y,measurable_const,by simp,by simp⟩
    obtain ⟨Z,hz,hA,hZ⟩ := ih he
    let U := {x | P x y ≤ P x (Z x)}
    have hu : MeasurableSet U := measurableSet_le
      (((ContinuousLinearMap.apply ℝ ℝ y).continuous.measurable).comp h)
      ((show Continuous (fun p : Dual n × Space n => p.1 p.2) from
        continuous_fst.clm_apply continuous_snd).measurable.comp (h.prodMk hz))
    refine ⟨U.piecewise Z (fun _ => y),hz.piecewise hu measurable_const,?_,?_⟩
    · intro x
      by_cases hu' : x∈U
      · rw [piecewise_eq_of_mem _ _ _ hu']
        exact mem_insert_of_mem _ (hA x)
      rw [piecewise_eq_of_not_mem _ _ _ hu']
      exact mem_insert _ _
    intro x z hz'
    by_cases hu' : x∈U
    · rw [piecewise_eq_of_mem _ _ _ hu']
      rcases hz' with rfl|hz'
      · exact hu'
      exact hZ x z hz'
    rw [piecewise_eq_of_not_mem _ _ _ hu']
    rcases hz' with rfl|hz'
    · exact le_rfl
    exact (hZ x z hz').trans (le_of_not_ge hu')

def tilt (P : Space n → Dual n) (b : Dual n) (t : ℝ) (x : Space n) : Dual n :=
  P x + t • b + t^2 • (innerSL ℝ x)

theorem strict_tilt (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y)) (ht : 0<t)
    (b : Dual n) (hx : x∈S) (hy : y∈S) (he : x≠y) :
    0 < (tilt P b t x-tilt P b t y) (x-y) := by
  have hd := h _ hx _ hy
  have hp := mul_pos (sq_pos_of_pos ht) (real_inner_self_pos.mpr (sub_ne_zero.mpr he))
  rw [inner_sub_left] at hp
  simp only [tilt,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply] at hd ⊢
  linarith only [hp,hd]

theorem finite_select (hP : Measurable P) (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y))
    (ht : 0<t) (b : Dual n) (hf : A.Finite) (ha : A.Nonempty) :
    ∃ Y, Select S (tilt P b t) Y ∧ (∀ x, Y x∈A) ∧ ∀ x y, y∈A →
      tilt P b t x y ≤ tilt P b t x (Y x) := by
  have hm : Measurable (tilt P b t) :=
    (hP.add measurable_const).add (measurable_const.smul (innerSL ℝ).continuous.measurable)
  obtain ⟨Y,hy,hi,hm'⟩ := finite_max hm hf ha
  exact ⟨Y,⟨hy,hf.subset (range_subset_iff.mpr hi),fun _ hx _ hy => strict_tilt h ht b hx hy,
    fun x _ y _ => hm' x _ (hi y)⟩,hi,hm'⟩

end Planar.OP
