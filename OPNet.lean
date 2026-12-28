import OPMonotone
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


theorem finite_opt {E : Type*} [MeasurableSpace E]
    (f : E → Space n → ℝ) (h : ∀ Z : E → Space n, Measurable Z → Measurable (fun x => f x (Z x))) {A : Set (Space n)} (hf : A.Finite)
    (ha : A.Nonempty) :
    ∃ Y : E → Space n, Measurable Y ∧ (∀ x, Y x∈A) ∧ ∀ x y, y∈A → f x y ≤ f x (Y x) := by
  induction A, hf using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ha).elim
  | @insert y A hy _ ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · subst A
      exact ⟨fun _ => y,measurable_const,by simp,by simp⟩
    obtain ⟨Z,hz,hA,hZ⟩ := ih he
    let U := {x | f x y ≤ f x (Z x)}
    have hu : MeasurableSet U := measurableSet_le
      (h (fun _ => y) measurable_const) (h Z hz)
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


def reward (p : Dual n) (b x : Space n) (t : ℝ) (u : Space n) :=
  p u - t * ‖b-u‖^2 + t^2 * ⟪x,u⟫

abbrev Param (n : ℕ) := Dual n × Space n × Space n

theorem opt_net (hk : PR.Solid K) (ht : 0<t) :
    ∃ Z : Param n → Space n, Measurable Z ∧ (range Z).Finite ∧
      (∀ a, Z a∈K) ∧ (∀ p b x a, reward p b x t (Z a) ≤ reward p b x t (Z (p,b,x))) ∧
      ∀ y∈K, ∃ u, dist y u < t^2 ∧
        ∀ p b x, reward p b x t u ≤ reward p b x t (Z (p,b,x)) := by
  obtain ⟨A,ha,hf,hc⟩ := finite_cover_balls_of_compact hk.compact (sq_pos_of_pos ht)
  have hu : A.Nonempty := by
    obtain ⟨x,hx⟩ := hk.nonempty
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨y,hy⟩
  let g := fun a : Param n => reward a.1 a.2.1 a.2.2 t
  have hm (Z : Param n → Space n) (hz : Measurable Z) : Measurable (fun a => g a (Z a)) := by
    have h₁ := (show Continuous (fun p : Dual n × Space n => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp (measurable_fst.prodMk hz)
    have h₂ := (show Continuous (fun p : Space n × Space n => ⟪p.1,p.2⟫) from
      continuous_fst.inner continuous_snd).measurable.comp (measurable_snd.snd.prodMk hz)
    exact (h₁.sub (measurable_const.mul ((measurable_snd.fst.sub hz).norm.pow_const _))).add
      (measurable_const.mul h₂)
  obtain ⟨Z,hz,hi,he⟩ := finite_opt g hm hf hu
  refine ⟨Z,hz,hf.subset (range_subset_iff.mpr hi),fun x => ha (hi x),
    fun p b x a => he (p,b,x) _ (hi a),?_⟩
  intro y hy
  obtain ⟨u,hu,hd⟩ := mem_iUnion₂.mp (hc hy)
  exact ⟨u,hd,fun p b x => he (p,b,x) _ hu⟩

end Planar.OP
