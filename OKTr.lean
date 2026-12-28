import NKTrial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {v w : ℝ}

def tr (u t γ a b : ℝ) := LB.slice u (γ*(b-a)) (t+γ*a)
def rem (u a b : ℝ) := (u-1)/2*a^2 + a*b
def lin (u a b : ℝ) := u*a+b

theorem mem_tr : x ∈ tr u t γ a b ↔
    x 0 ∈ Icc 0 (t+γ*a) ∧ x 1 ∈ Icc 0 (t+γ*b+(u-1)*x 0) := by
  simp only [tr,LB.slice,mem_setOf_eq]
  rw [show t+γ*a+γ*(b-a)=t+γ*b by ring]

theorem tr_inter (hγ : 0≤γ) (u t a b v w : ℝ) :
    tr u t γ a b ∩ tr u t γ v w = tr u t γ (min a v) (min b w) := by
  ext x
  simp only [mem_inter_iff,mem_tr,mem_Icc,mul_min_of_nonneg _ _ hγ,add_min,min_add,le_min_iff]
  tauto

theorem tr_vol (hu : 0<u) (hγ : 0≤γ) (ha : 0≤t+γ*a) (hab : a≤b) :
    volume.real (tr u t γ a b) =
      V₀ u*t^2 + γ*t*lin u a b + γ^2*rem u a b := by
  rw [tr,slice_volume hu (mul_nonneg hγ (sub_nonneg.mpr hab)) ha,V₀,rem,lin]
  ring

theorem tr_solid (hu : 0<u) (hγ : 0≤γ) (ha : 0<t+γ*a) (hab : a≤b) :
    Solid (tr u t γ a b) ∧ 0 ∈ tr u t γ a b := by
  have h := mul_nonneg hγ (sub_nonneg.mpr hab)
  refine ⟨⟨LB.compact ..,?_,?_⟩,LB.zero_mem u h ha.le⟩
  · intro x hx y hy α β hp hq he
    have hz := LB.mix hp hq he hx hy
    rwa [← add_mul,he,one_mul] at hz
  rw [tr,slice_volume hu h ha.le]
  exact add_pos_of_pos_of_nonneg (mul_pos (vol_pos hu) (pow_pos ha _)) (mul_nonneg h ha.le)

theorem tr_zero (u t γ : ℝ) : tr u t γ 0 1 = LB.slice u γ t := by simp [tr]

theorem tr_shell (u γ a b d t : ℝ) (ht : 0<t+γ*d) :
    shell (tr u 1 γ a b) 0 (t+γ*d) =
      tr u t γ (d+a*(t+γ*d)) (d+b*(t+γ*d)) := by
  ext x
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_tr] at hx ⊢
    obtain ⟨⟨h0,h1⟩,h2,h3⟩ := hx
    simp only [zero_add,PiLp.smul_apply,smul_eq_mul,mem_Icc]
    exact ⟨⟨mul_nonneg ht.le h0,by linarith only [mul_le_mul_of_nonneg_left h1 ht.le]⟩,
      mul_nonneg ht.le h2,by linarith only [mul_le_mul_of_nonneg_left h3 ht.le]⟩
  rw [mem_tr]
  rintro ⟨⟨h0,h1⟩,h2,h3⟩
  refine ⟨(t+γ*d)⁻¹ • x,?_,by dsimp only;rw [zero_add,smul_inv_smul₀ ht.ne']⟩
  rw [mem_tr]
  simp only [PiLp.smul_apply,smul_eq_mul,mem_Icc]
  refine ⟨⟨mul_nonneg (inv_pos.mpr ht).le h0,?_⟩,
    mul_nonneg (inv_pos.mpr ht).le h2,?_⟩
  · rw [inv_mul_le_iff₀ ht]
    linarith only [h1]
  rw [mul_left_comm (u-1),← sub_le_iff_le_add,← mul_sub,inv_mul_le_iff₀ ht]
  linarith only [h3]

end Planar.OK
