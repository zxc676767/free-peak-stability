import MTSlope

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

theorem Adm.primitive (h : Adm I R) (hd : Dom I) (hx : x ∈ I) :
    IntegrableOn (rd R) (Ioc 0 x) ∧ (∫ t in Ioc 0 x, rd R t) ≤ R x := by
  have hp := hd.pos _ hx
  let a := fun i : ℕ => x/((i:ℝ)+1)
  have ha (i) : 0 < a i := div_pos hp (by positivity)
  have hb (i) : a i ≤ x := div_le_self hp.le (by simp)
  have hc := fun i => h.rd_local hd (ha i) hx (hb i)
  have he (i) : (∫ t in Ioc (a i) x, rd R t) ≤ R x := by
    rw [(hc i).2]
    exact sub_le_self _ (h.nn _ (hd.lower hx (ha i) (hb i)))
  have ht : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (g:=fun i : ℕ => (i:ℝ)+1)
      (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop x
  have hi : IntegrableOn (rd R) (Ioc 0 x) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I:=R x)
      (fun i => (hc i).1) ht
    filter_upwards with i
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc ?_)) (he i)
    intro t hh
    exact Real.norm_of_nonneg (h.rd_nn hd (hd.lower hx ((ha i).trans hh.1) hh.2))
  have hu : (⋃ i, Ioc (a i) x) = Ioc 0 x := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨(ha i).trans hi.1,hi.2⟩
    intro hh
    obtain ⟨i,h'⟩ := (ht.eventually (gt_mem_nhds hh.1)).exists
    exact ⟨i,h',hh.2⟩
  have hm : Monotone (fun i => Ioc (a i) x) := by
    intro i j hij
    apply Ioc_subset_Ioc _ le_rfl
    unfold a
    gcongr
  have hl := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm (f:=rd R)
    (by rwa [hu] : IntegrableOn (rd R) (⋃ i, Ioc (a i) x) volume)
  rw [hu] at hl
  exact ⟨hi,le_of_tendsto hl (Eventually.of_forall he)⟩

theorem Adm.intercept (h : Adm I R) (hd : Dom I) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ t ∈ I, R t = α + ∫ x in Ioc 0 t, rd R x := by
  obtain ⟨x,hx⟩ := hd.nonempty
  let U := fun t => ∫ x in Ioc 0 t, rd R x
  have eq (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      R a - U a = R b - U b := by
    have hp := hd.pos _ ha
    have hi := (h.primitive hd ha).1
    obtain ⟨hj,he⟩ := h.rd_local hd hp hb hab
    have hl := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc hi hj
    rw [Ioc_union_Ioc_eq_Ioc hp.le hab,he] at hl
    unfold U
    linarith only [hl]
  refine ⟨R x - U x,sub_nonneg.mpr (h.primitive hd hx).2,?_⟩
  intro t ht
  apply sub_eq_iff_eq_add.mp
  rcases le_total t x with h|h
  · exact eq t x ht hx h
  exact (eq x t hx ht h).symm

end Planar.MT
