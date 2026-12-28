import BBWProbe
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

def fan {m : ℕ} (A : Set (Space m)) := convexHull ℝ (insert 0 A)

theorem base {m : ℕ} (A : Set (Space m)) : A⊆fan A :=
  (subset_insert _ _).trans (subset_convexHull ℝ _)

theorem tip {m : ℕ} (A : Set (Space m)) : 0∈fan A :=
  subset_convexHull ℝ _ (mem_insert _ _)

theorem fan_convex {m : ℕ} (A : Set (Space m)) : Convex ℝ (fan A) := convex_convexHull _ _

theorem rays {m : ℕ} {A : Set (Space m)} (hv : Convex ℝ A) (ha : A.Nonempty)
    {x : Space m} (hx : x∈fan A) : ∃ y∈A, ∃ t∈Icc (0:ℝ) 1, t • y=x := by
  let S := {x | ∃ y∈A, ∃ t∈Icc (0:ℝ) 1, t • y=x}
  have ht : 0∈S := ⟨_,ha.choose_spec,0,left_mem_Icc.mpr zero_le_one,zero_smul _ _⟩
  have hc : Convex ℝ S := by
    rintro _ ⟨y,hy,r,hr,rfl⟩ _ ⟨z,hz,t,ht',rfl⟩ a b ha' hb h
    rw [smul_smul,smul_smul]
    have hl := mul_nonneg ha' hr.1
    have hh := mul_nonneg hb ht'.1
    rcases (add_nonneg hl hh).eq_or_lt with h₁|h₁
    · rw [show a*r=0 by linarith only [h₁,hl,hh],show b*t=0 by linarith only [h₁,hl,hh]]
      rw [zero_smul,zero_smul,add_zero]; exact ht
    have h₂ : a*r+b*t≤1 := (add_le_add (mul_le_of_le_one_right ha' hr.2)
      (mul_le_of_le_one_right hb ht'.2)).trans_eq h
    refine ⟨_,hv hy hz (div_nonneg hl h₁.le) (div_nonneg hh h₁.le)
      (by rw [← add_div,div_self h₁.ne']),_,⟨h₁.le,h₂⟩,?_⟩
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h₁.ne',mul_div_cancel₀ _ h₁.ne']
  exact convexHull_min (insert_subset ht (show A⊆S from fun x h =>
    ⟨x,h,1,right_mem_Icc.mpr zero_le_one,one_smul _ _⟩)) hc hx

theorem fan_compact {m : ℕ} {A : Set (Space m)} (hk : IsCompact A) (hv : Convex ℝ A)
    (ha : A.Nonempty) : IsCompact (fan A) := by
  have he : fan A = (fun p : ℝ × Space m => p.1 • p.2) '' (Icc (0:ℝ) 1 ×ˢ A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,t,ht,rfl⟩ := rays hv ha hx
      exact ⟨(t,y),⟨ht,hy⟩,rfl⟩
    rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
    exact shrink (fan_convex A) (tip A) ht (Set.smul_mem_smul_set (base A hy))
  rw [he]
  exact (isCompact_Icc.prod hk).image (continuous_fst.smul continuous_snd)

end Planar.BCW
