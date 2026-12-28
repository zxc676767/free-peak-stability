import HGTransfer
import HGHom

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

/-- Level bodies in affine radius coordinates. Neither the normalization factor
nor the choice of vertex is assumed optimal. -/
def body (s : ℝ) (f : Space n → ℝ) (k c : ℝ) (z : Space n) (t : ℝ) :=
  {x | z + (k*(t+c)) • x ∈ BP.K s f t}

theorem body_solid (hf : Law s f) (hk : 0 < k) (hc : 0 ≤ c)
    (z : Space n) (ht : t ∈ BP.interval s) : PR.Solid (body s f k c z t) := by
  have hp := mul_pos hk (add_pos_of_pos_of_nonneg ht.1 hc)
  have hl : PR.Solid (BP.K s f t) := PR.level_solid hf (PR.time_pos ht)
  have he : body s f k c z t =
      dilate ((fun x => -z+x) '' BP.K s f t) 0 ((k*(t+c))⁻¹) := by
    ext x
    constructor
    · intro hx
      refine ⟨_,⟨_,hx,rfl⟩,?_⟩
      simp only [hom,smul_zero,add_zero,neg_add_cancel_left,inv_smul_smul₀ hp.ne']
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    show z + (k*(t+c)) • _ ∈ BP.K s f t
    rw [hom,smul_zero,add_zero,smul_inv_smul₀ hp.ne',add_neg_cancel_left]
    exact hy
  rw [he]
  exact (hl.translate (-z)).dilation 0 (inv_pos.mpr hp)

theorem shell_body (f : Space n → ℝ) (hk : 0<k) (hc : 0≤c)
    (z : Space n) (ht : t ∈ BP.interval s) :
    shell (body s f k c z t) z (k*(t+c)) = BP.K s f t := by
  have hp := mul_pos hk (add_pos_of_pos_of_nonneg ht.1 hc)
  ext x
  rw [shell_iff hp,body,mem_setOf_eq,smul_inv_smul₀ hp.ne',add_sub_cancel]

theorem body_mix (hf : Law s f) (hc : 0≤c) (k : ℝ) (z : Space n)
    (ht : t ∈ BP.interval s) (hu : u ∈ BP.interval s) (hv : v ∈ BP.interval s)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : a*t+(1-a)*u=v) :
    let r := a*(t+c)/(v+c)
    ∀ x∈body s f k c z t, ∀ y∈body s f k c z u, r • x+(1-r) • y ∈ body s f k c z v := by
  intro r x hx y hy
  have hp := add_pos_of_pos_of_nonneg hv.1 hc
  have he₁ : k*(v+c)*r = a*(k*(t+c)) := by
    unfold r
    rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
    ring
  have he₂ : k*(v+c)*(1-r) = (1-a)*(k*(u+c)) := by
    rw [mul_sub,mul_one,he₁]
    linear_combination -k * he
  have he₃ : z+(k*(v+c)) • (r • x+(1-r) • y) =
      a • (z+(k*(t+c)) • x)+(1-a) • (z+(k*(u+c)) • y) := by
    rw [smul_add,smul_smul,smul_smul,he₁,he₂,smul_add,smul_add (1-a),
      add_add_add_comm (a • z),← add_smul,add_sub_cancel,one_smul,smul_smul,smul_smul]
  have hm := hf.level_mix (x:=time s t) (y:=time s u) (z:=time s v)
    ha (sub_nonneg.mpr ha') (by ring) (by rw [T_time ht,T_time hu,T_time hv,he]) _ hx _ hy
  show z+(k*(v+c)) • (r • x+(1-r) • y) ∈ BP.K s f v
  rw [he₃]
  exact hm

end Planar.HG
