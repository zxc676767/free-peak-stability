import XSDown
import XSFlow
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

theorem raised (S : KG.Profile A) (hg : 0≤γ) (ht : 0<t) (x : E) :
    x∈body A γ t ↔ ∃ r∈Icc (0:ℝ) 1, x 0=t*(S.left+S.width*r) ∧
      x 1∈Icc (t*(-S.lo r)) (t*S.hi r+γ) := by
  rw [body_eq A γ ht.le,show t • A+PX.vertical γ=t • (A+PX.vertical (γ/t)) by
      simpa only [mul_one,one_smul,mul_div_cancel₀ _ ht.ne'] using
        (scale_layer (A:=A) ht (γ/t) 1),dilation,shell_iff ht,sub_zero]
  have col (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (he : x 0=t*(S.left+S.width*r)) :
      t⁻¹ • x ∈ pull (A+PX.vertical (γ/t)) ↔ x 1∈Icc (t*(-S.lo r)) (t*S.hi r+γ) := by
    have h₀ : splitE (t⁻¹ • x) = (S.left+S.width*r,x 1/t) := by
      apply Prod.ext
      · change t⁻¹*x 0=S.left+S.width*r
        rw [he,inv_mul_cancel_left₀ ht.ne']
      exact (div_eq_inv_mul (x 1) t).symm
    rw [pull,mem_preimage,h₀]
    change x 1/t ∈ Prod.mk (S.left+S.width*r) ⁻¹' (A+PX.vertical (γ/t)) ↔ _
    rw [PX.vertical_slice S (div_nonneg hg ht.le) hr,mem_Icc,mem_Icc,
      le_div_iff₀' ht,div_le_iff₀' ht,mul_add,mul_div_cancel₀ _ ht.ne']
  constructor
  · intro hx
    have hu : t⁻¹*x 0 ∈ Icc S.left (S.left+S.width) := by
      obtain ⟨a,ha,b,hb,hm⟩ := (show splitE (t⁻¹ • x) ∈ A+PX.vertical (γ/t) from hx)
      have he : a.1+b.1=t⁻¹*x 0 := congrArg Prod.fst hm
      rw [(PX.vertical_mem.mp hb).1,add_zero] at he
      exact he ▸ S.support a ha
    let r := (t⁻¹*x 0-S.left)/S.width
    have hr : r∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hu.1) S.pos.le,
      (div_le_one S.pos).mpr (by linarith only [hu.2])⟩
    have he : x 0=t*(S.left+S.width*r) := by
      unfold r
      rw [mul_div_cancel₀ _ S.pos.ne',add_sub_cancel,mul_inv_cancel_left₀ ht.ne']
    exact ⟨r,hr,he,(col r hr he).mp hx⟩
  rintro ⟨r,hr,he,hx⟩
  exact (col r hr he).mpr hx

theorem press (S : KG.Profile A) (hv : volume.real A=1) (hg : 0≤γ) (ht : 0<t) :
    OK.down (body A γ t) ⊆ body (flat A) γ t := by
  rintro z ⟨a,ha,b,hb,hx,hy,hz,he⟩
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := (raised S hg ht a).mp ha
  obtain ⟨q,hq,g₁,g₂,g₃⟩ := (raised S hg ht b).mp hb
  have hu : r=q := by
    apply mul_left_cancel₀ S.pos.ne'
    apply add_left_cancel (a:=S.left)
    exact mul_left_cancel₀ ht.ne' (h₁.symm.trans (hx.trans (hy.symm.trans g₁)))
  subst q
  refine (raised (flattened S hv) hg ht z).mpr ⟨r,hr,hx.symm.trans h₁,?_,?_⟩
  · simpa [flattened] using hz
  change z 1 ≤ t*(S.hi r+S.lo r)+γ
  linarith only [g₃,h₂,he]

end Planar.XS
