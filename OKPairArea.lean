import OKSharpV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}

def segment (u t γ X Y L : ℝ) := {x : E | x 0∈Icc (γ*L) (t+γ*X) ∧
  x 1∈Icc 0 (t+γ*Y+(u-1)*x 0)}

theorem seg_repr (u t γ X Y L : ℝ) : segment u t γ X Y L =
    LP.move (NK.vec (-(γ*L))) (tr u t γ (X-L) (Y+(u-1)*L)) := by
  ext x
  rw [moved_iff,mem_tr]
  simp only [segment,mem_setOf_eq,mem_Icc,PiLp.add_apply,NK.vec0,NK.vec1,add_zero]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    exact ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,h₃,by linarith only [h₄]⟩

theorem seg_comp (u t γ X Y L : ℝ) : IsCompact (segment u t γ X Y L) := by
  rw [seg_repr]
  exact (LB.compact ..).image (continuous_id.sub continuous_const)

theorem seg_vol (hu : 0<u) (hg : 0≤γ) (hx : 0≤t+γ*(X-L)) (hy : X≤Y+u*L) :
    volume.real (segment u t γ X Y L)=V₀ u*t^2+γ*t*(lin u X Y-L)+
    γ^2*(rem u X Y-rem u L Y) := by
  rw [seg_repr,LP.move_vol,tr_vol hu hg hx (by linarith only [hy])]
  unfold lin rem
  ring

theorem seg_inter (hg : 0≤γ) (u t X Y L : ℝ) :
    tr u t γ X Y ∩ segment u t γ X Y L = segment u t γ X Y (max 0 L) := by
  ext x
  simp only [segment,mem_setOf_eq,mem_inter_iff,mem_tr,mem_Icc,mul_max_of_nonneg _ _ hg,
    mul_zero,max_le_iff]
  tauto

theorem bal_triangle {S T U : Set E} (hs : IsCompact S) (ht : IsCompact T) (hu : IsCompact U)
    (a b : ℝ) : bal (a+b) S U ≤ bal a S T+bal b T U := by
  rw [bal_diff _ _ _ hs hu,bal_diff _ _ _ hs ht,bal_diff _ _ _ ht hu,max_le_iff]
  constructor
  · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    linarith only [diff_tri (B:=U) hs ht]
  refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  linarith only [diff_tri (B:=S) hu ht]

theorem seg_cost (hu : 0<u) (hg : 0≤γ) (ht : 0≤t) (hx : 0≤t+γ*X)
    (hl : 0≤t+γ*(X-L)) (hy : X≤Y+u*L) (hxy : X≤Y)
    (h₁ : |L|≤k) (h₂ : |Y|≤k) (h₃ : |L-Z|≤D) :
    bal (γ*t*Z) (tr u t γ X Y) (segment u t γ X Y L) ≤
    γ*t/2*|Z| + γ*t*D + 2*γ^2*((|(u-1)/2|+1)*k^2) := by
  have hh : 0≤t+γ*(X-max 0 L) := by
    rcases max_choice (0:ℝ) L with h|h <;> rw [h] <;> simp [hx,hl]
  have hm : X≤Y+u*max 0 L := by
    linarith only [hy,mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) L) hu.le]
  have h₄ : |max 0 L|≤k := by
    rcases max_choice (0:ℝ) L with h|h <;> rw [h] <;> simp [h₁,(abs_nonneg L).trans h₁]
  have hr := abs_le.mp (rem_le h₁ h₂ u)
  have hr' := abs_le.mp (rem_le h₄ h₂ u)
  have hz : 2*max 0 L-L=|L| := by
    rcases le_total 0 L with h|h
    · rw [max_eq_right h,abs_of_nonneg h];ring
    rw [max_eq_left h,abs_of_nonpos h];ring
  have h₅ : |L|≤|Z|+D := by
    simpa using (abs_sub_le L Z 0).trans (add_le_add h₃ le_rfl) |>.trans_eq (add_comm _ _)
  rw [bal_eq _ (tr u t γ X Y) _ (LB.compact ..) (seg_comp ..),seg_inter hg,tr_vol hu hg hx hxy,
    seg_vol hu hg hl hy,seg_vol hu hg hh hm,sub_le_iff_le_add,max_le_iff]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hg ht)
  have h₇ := congrArg (γ*t*·) hz
  dsimp only at h₇
  have h₈ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1 (mul_nonneg hg ht)
  have h₉ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 (mul_nonneg hg ht)
  have h₁₀ := mul_le_mul_of_nonneg_left hr.1 (sq_nonneg γ)
  have h₁₁ := mul_le_mul_of_nonneg_left hr'.2 (sq_nonneg γ)
  have hv : 0≤γ^2*((|(u-1)/2|+1)*k^2) := by positivity
  constructor
  · linear_combination h₆ / 2 + h₇ / 2 + h₉ / 2 + h₁₁ + hv
  linear_combination h₆ / 2 + h₇ / 2 + h₈ / 2 + h₁₀ + h₁₁

end Planar.OK
