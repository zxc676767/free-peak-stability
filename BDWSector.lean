import BDWNarrow
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BDF

omit [Fintype ι] in
theorem sector (hh : ∀ i,0≤h i) (ht : 0<t) (hd : 0<δ) (hx : x∈narrow l h b a δ i t) :
    x ∈ (trial l h b t ∩ body l h a t) \ body l h b t ∧
    h i=0 ∧ b i<0 ∧ ∃ r : ℝ, l i x=r*(t*b i) ∧
      ∀ j, j≠i → l j x<r*(h j+t*b j) := by
  unfold narrow at hx
  split at hx
  case isFalse => exact False.elim hx
  rename_i hi
  obtain ⟨hc,hr⟩ := hx
  have hz := mul_neg_of_pos_of_neg ht hi.2.1
  have hr' : 0<l i x/(t*b i) := (hd.trans_le (le_max_left ..)).trans_le hr.1
  have hne : x≠0 := fun he => by simp [he] at hr'
  rw [cone_eq hi.1] at hc
  obtain ⟨y,hy,r,hry,rfl⟩ := rays' (convex_moving ..) hc hne
  have hi' : l i y=t*b i := by
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi.1,zero_add,inset,if_pos rfl] using hy.2
  have he : l i (r • y)=r*(t*b i) := by rw [map_smul,smul_eq_mul,hi']
  change l i (r • y)/(t*b i) ∈ Icc _ _ at hr
  rw [he,mul_div_cancel_right₀ _ hz.ne] at hr
  have hd' := (le_max_left _ _).trans hr.1
  have hr₀ := hd.trans_le hd'
  have hr₁ := hr.2.trans_lt (sub_lt_self _ hd)
  have hj (j) (hji : j≠i) : l j y < h j+t*b j := by
    have hle : inset b a i δ j<b j := by
      rw [inset,if_neg hji]
      exact (min_le_left ..).trans_lt (sub_lt_self _ zero_lt_one)
    exact (hy.1 j).trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left hle ht) _)
  have hmem : y∈body l h b t := by
    apply (row ..).mpr
    intro j
    by_cases h : j=i
    · subst j;rw [hi',hi.1,zero_add]
    exact (hj j h).le
  refine ⟨⟨⟨BAP.shrink (fan_convex _) (tip _) hry (Set.smul_mem_smul_set (base _ hmem)),?_⟩,
    ?_⟩,hi.1,hi.2.1,r,he,?_⟩
  · apply (row ..).mpr
    intro j
    by_cases h : j=i
    · subst j
      rw [hi.1,zero_add,he,mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((div_le_iff_of_neg hi.2.1).mp
        ((le_max_right _ _).trans hr.1)) ht.le
    rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hy.1 j) hr₀.le).trans
      (squeeze_row (hh j) hd' hry.2 hd ht (by rw [inset,if_neg h];exact min_le_right ..))
  · intro hx
    have hf := (row ..).mp hx i
    rw [hi.1,zero_add,he] at hf
    exact not_le.mpr (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_neg_right hr₁ hz)) hf
  intro j hji
  rw [map_smul,smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hj j hji) hr₀

end Planar.BDW
