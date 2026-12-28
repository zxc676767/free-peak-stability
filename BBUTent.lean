import BAVRecovery
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

def tent (n : ℕ) (ε u v : ℝ) : Set (Space n) :=
  {x | x∈box n ∧ ε≤depth x ∧ -width n v≤total n x ∧
    ∀ i, ε/(n:ℝ)*(u-depth x) ≤ (u-ε)*(1-x i)}

theorem contains (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1) :
    mark n ε ∈ tent n ε u v := by
  have hd : depth (mark n ε)=ε := by rw [depth,mark_total hn,width];ring
  refine ⟨(mark_mem hn hε).1,hd.ge,?_,?_⟩
  · rw [mark_total hn]
    linarith only [width_pos hn hε,width_pos hn hv]
  intro i
  rw [hd,mark,corner_apply,width]
  have h : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  apply le_of_eq
  field_simp
  ring

theorem tent_convex (n : ℕ) (ε u v : ℝ) : Convex ℝ (tent n ε u v) := by
  intro x hx y hy a b ha hb h
  have he : depth (a • x+b • y)=a*depth x+b*depth y := by
    rw [depth,depth,depth,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination -(n:ℝ)*h
  refine ⟨fun i => convex_Icc _ _ (hx.1 i) (hy.1 i) ha hb h,?_,?_,?_⟩
  · rw [he]
    simpa only [←add_mul,h,one_mul] using add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simpa only [←add_mul,h,one_mul] using add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
  intro i
  rw [he]
  change _ ≤ (u-ε)*(1-(a*x i+b*y i))
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 i) ha)
    (mul_le_mul_of_nonneg_left (hy.2.2.2 i) hb)
  linear_combination h₁+((u-ε)-ε/(n:ℝ)*u)*h

theorem tent_compact (n : ℕ) (ε u v : ℝ) : IsCompact (tent n ε u v) := by
  have h : Continuous (fun x : Space n => depth x) := continuous_const.sub (total n).continuous
  have h₁ : IsClosed {x : Space n | ∀ i, ε/(n:ℝ)*(u-depth x) ≤ (u-ε)*(1-x i)} := by
    rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_const.mul (continuous_const.sub h))
      (continuous_const.mul (continuous_const.sub (axis i).continuous))
  have h₂ : IsCompact (box n) := HB.rect_compact _ _
  exact h₂.inter_right ((isClosed_le continuous_const h).inter
    ((isClosed_le continuous_const (total n).continuous).inter h₁))

theorem sloped (hε : 0<ε) (hu : ε<u) (hx : x∈box n) (hd : u≤depth x) (i : Fin n) :
    ε/(n:ℝ)*(u-depth x) ≤ (u-ε)*(1-x i) :=
  le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd))
    (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (hx i).2))

theorem inner (hε : 0<ε) (hu : ε<u) (hw : u≤w) (hv : v≤w) :
    cut n w ⊆ tent n ε u v := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |total n x|≤width n w from hx.2)
  have hh : u≤depth x := by unfold depth;unfold width at h₂;linarith
  exact ⟨hx.1,hu.le.trans hh,(neg_le_neg (sub_le_sub_left hv _)).trans h₁,sloped hε hu hx.1 hh⟩

end Planar.BBU
