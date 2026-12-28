import NJAlong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n} {L' : ℝ≥0}

def diff (F G : Space n → Space n) (x : Space n) := ‖F x-G x‖^2

theorem shell_ray (hF : LipschitzWith L F) (hG : LipschitzWith L' G)
    (hd : ∀ᵐ t ∂volume.restrict Ipos, DifferentiableAt ℝ F (z+t • ω.1))
    (hd' : ∀ᵐ t ∂volume.restrict Ipos, DifferentiableAt ℝ G (z+t • ω.1))
    (hi : IntegrableOn (along z (cost A F) ω) Ipos)
    (hi' : IntegrableOn (along z (cost B G) ω) Ipos)
    (hj : IntegrableOn (along z (S.indicator (diff F G)) ω) Ipos)
    (hm : 0<m) (ht : 0<τ) (ha : m≤r-2*τ)
    (h₁ : |a-r|≤τ) (h₂ : |b-r|≤τ)
    (hA : ∀ t∈Ioc 0 a, z+t • ω.1 ∈ A)
    (hB : ∀ t∈Ioc 0 b, z+t • ω.1 ∈ B)
    (hs : ∀ t∈Ioc (r-2*τ) (r-τ), z+t • ω.1 ∈ S) :
    τ * ‖F (z+a • ω.1)-G (z+b • ω.1)‖^2 ≤
      3 * (τ * (3*τ * (coeff n m * rad z (cost A F) ω)) +
        coeff n m * rad z (S.indicator (diff F G)) ω +
        τ * (3*τ * (coeff n m * rad z (cost B G) ω))) := by
  let d := fun t : ℝ => diff F G (z+t • ω.1)
  let I := Ioc (r-2*τ) (r-τ)
  let p := 3*τ * (coeff n m * rad z (cost A F) ω)
  let q := 3*τ * (coeff n m * rad z (cost B G) ω)
  have hh (t : ℝ) (hx : t∈I) :
      ‖F (z+a • ω.1)-G (z+b • ω.1)‖^2 ≤ 3*(p+d t+q) := by
    have hmt := ha.trans hx.1.le
    have hat : t≤a := by linarith only [(abs_le.mp h₁).1,hx.2]
    have hbt : t≤b := by linarith only [(abs_le.mp h₂).1,hx.2]
    have hp := ray_bound (τ:=τ) hF hd hi hm hmt hat (by linarith only [(abs_le.mp h₁).2,hx.1])
      (fun _ hy => hA _ ⟨lt_trans (hm.trans_le hmt) hy.1,hy.2⟩)
    have hq := ray_bound (τ:=τ) hG hd' hi' hm hmt hbt (by linarith only [(abs_le.mp h₂).2,hx.1])
      (fun _ hy => hB _ ⟨lt_trans (hm.trans_le hmt) hy.1,hy.2⟩)
    rw [norm_sub_rev] at hp hq
    exact (tri_sq _ (F (z+t • ω.1)) (G (z+t • ω.1)) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp le_rfl) hq) (by norm_num))
  have hc : Continuous d := by
    have h : Continuous (fun t : ℝ => z+t • ω.1) := by fun_prop
    exact ((hF.continuous.comp h).sub (hG.continuous.comp h)).norm.pow 2
  have hu := (hc.integrableOn_Icc (μ:=volume) (a:=r-2*τ) (b:=r-τ)).mono_set Ioc_subset_Icc_self
  have hp : IntegrableOn (fun _ : ℝ => p) I := integrable_const _
  have hq : IntegrableOn (fun _ : ℝ => q) I := integrable_const _
  have he := setIntegral_mono_on (integrable_const (μ:=volume.restrict I)
    (‖F (z+a • ω.1)-G (z+b • ω.1)‖^2))
    (((hp.integrable.add hu).add hq).const_mul (3:ℝ)) measurableSet_Ioc hh
  have hI : volume.real I = τ := by
    unfold I
    rw [Real.volume_real_Ioc,show r-τ-(r-2*τ)=τ by ring,max_eq_left ht.le]
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add (f:=fun x => p+d x) (hp.integrable.add hu) hq,
    integral_add hp hu,setIntegral_const,setIntegral_const,setIntegral_const,hI,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  have hc' := along_bound hm ha hj (fun x => indicator_nonneg
    (fun _ _ => sq_nonneg _) x) (f:=d) (fun _ => sq_nonneg _)
    (fun t ht => (indicator_of_mem (hs t ht) (diff F G)).symm)
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hc') le_rfl)
    (by norm_num))

end Planar.NJ

