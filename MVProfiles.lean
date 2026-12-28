import MVWeights
import MTCommon

/-! Elementary operations on admissible profiles. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.MT.Var
variable {I : Set ℝ} {R S : ℝ → ℝ} {a b : ℝ}

theorem growth (hd : Dom I) (h : Adm I R) : LinearGrowth I R := by
  obtain ⟨C,hC,he⟩ := h.bound hd
  refine ⟨h.cont hd,C,hC,?_⟩
  intro t ht
  rw [abs_of_nonneg (h.nn t ht)]
  exact he t ht

theorem growth_sub (h : LinearGrowth I R) (h' : LinearGrowth I S) :
    LinearGrowth I (fun t => R t - S t) := by
  obtain ⟨C,hC,he⟩ := h.bound
  obtain ⟨D,hD,hf⟩ := h'.bound
  refine ⟨h.cont.sub h'.cont,C+D,add_pos hC hD,?_⟩
  intro t ht
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (he t ht) (hf t ht))

theorem adm_zero (hd : Dom I) : Adm I (fun _ => 0) :=
  ⟨fun _ _ => le_rfl,fun _ _ _ _ _ => le_rfl,
    ⟨hd.convex,fun _ _ _ _ _ _ _ _ _ => by simp⟩⟩

theorem adm_add (h : Adm I R) (h' : Adm I S) : Adm I (fun t => R t + S t) :=
  ⟨fun t ht => add_nonneg (h.nn t ht) (h'.nn t ht),
   fun _ hx _ hy he => add_le_add (h.mono hx hy he) (h'.mono hx hy he),h.conc.add h'.conc⟩

theorem adm_mul (ha : 0 ≤ a) (h : Adm I R) : Adm I (fun t => a * R t) :=
  ⟨fun t ht => mul_nonneg ha (h.nn t ht),
   fun _ hx _ hy he => mul_le_mul_of_nonneg_left (h.mono hx hy he) ha,h.conc.smul ha⟩

theorem strict_mul (ha : 0 < a) (h : StrictConcaveOn ℝ I R) :
    StrictConcaveOn ℝ I (fun t => a*R t) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy hxy b c hb hc he
  have hh := mul_lt_mul_of_pos_left (h.2 hx hy hxy hb hc he) ha
  simp only [smul_eq_mul] at hh ⊢
  linarith only [hh]

theorem adm_sum {ι : Type*} (hd : Dom I) {G : ι → ℝ → ℝ} (h : ∀ j, Adm I (G j))
    (A : Finset ι) : Adm I (fun t => ∑ j ∈ A, G j t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using adm_zero hd
  | @insert j A hj ih =>
    simp only [Finset.sum_insert hj]
    exact adm_add (h j) ih

theorem strict_profile (hd : Dom I) : ∃ G, Adm I G ∧ StrictConcaveOn ℝ I G := by
  let G : ℝ → ℝ := fun t => t / (1+t)
  have hs : StrictConcaveOn ℝ I G := by
    refine ⟨hd.convex,?_⟩
    intro x hx y hy hxy a b ha hb he
    have hp := hd.pos _ hx
    have hq := hd.pos _ hy
    have hn := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    simp only [G,smul_eq_mul]
    field_simp
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [show b = 1-a by linarith] at hn ⊢
    linarith only [hn]
  refine ⟨G,⟨fun t ht => div_nonneg (hd.pos t ht).le (add_pos one_pos (hd.pos t ht)).le,
    ?_,hs.concaveOn⟩,hs⟩
  intro x hx y hy he
  exact (div_le_div_iff₀ (add_pos one_pos (hd.pos _ hx)) (add_pos one_pos (hd.pos _ hy))).mpr
    (by linarith)

end Planar.MT.Var
