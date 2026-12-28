import OPPower
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

def power (K : Set (Space n)) (ω : Dir n) := reach K ω.1 ^ n

theorem power_mass (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K) :
    Integrable (power K) (σ n) ∧ (∫ ω, power K ω ∂σ n) = volume.real K*n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have he := LD.mass (prof hk h₀)
  have hi := LD.primitive_int (prof hk h₀)
  change volume.real (center K 0) = (∫ ω : Dir n,
    (gauge (center K 0) ω.1)⁻¹ ^ Module.finrank ℝ (Space n) /
    ↑(Module.finrank ℝ (Space n)) ∂σ n) at he
  change Integrable (fun ω : Dir n => (gauge (center K 0) ω.1)⁻¹ ^
    Module.finrank ℝ (Space n) / ↑(Module.finrank ℝ (Space n))) (σ n) at hi
  rw [center_id,show Module.finrank ℝ (Space n)=n from finrank_euclideanSpace_fin] at he hi
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨?_,?_⟩
  · simpa only [div_mul_cancel₀ _ hn',power,reach] using hi.mul_const (n:ℝ)
  rw [integral_div] at he
  exact (eq_div_iff hn').mp he |>.symm

theorem ray_compare (h : Pair A B C) (hp : Touch C x p) :
    |supVal A p-1| ≤ 1 ∧
    reach A x ≤ reach C x*(1+(supVal A p-1)) ∧
    reach B x ≤ reach C x*(1-(supVal A p-1)) ∧
    loss A B C x*reach C x = 2*reach C x-reach A x-reach B x := by
  have hg := gauge_good h.c h.c0 hp.nz
  have he := sup_midpoint h.a h.b h.c h.mid p
  rw [hp.support] at he
  have ha := sup_mem h.a (interior_subset h.a0) p
  have hb := sup_mem h.b (interior_subset h.b0) p
  rw [map_zero] at ha hb
  refine ⟨abs_le.mpr ⟨by linarith only [ha],by linarith only [hb,he]⟩,?_,?_,?_⟩
  · rw [show reach C x=(gauge C x)⁻¹ from rfl,inv_mul_eq_div,le_div_iff₀ hg,← hp.eq]
    linarith only [ray_le h.a h.a0 hp.nz p]
  · rw [show reach C x=(gauge C x)⁻¹ from rfl,inv_mul_eq_div,le_div_iff₀ hg,← hp.eq]
    linarith only [ray_le h.b h.b0 hp.nz p,he]
  rw [loss,sub_mul,show reach C x=(gauge C x)⁻¹ from rfl,mul_inv_cancel_right₀ hg.ne']
  ring

theorem loss_power (hn : 0<n) (h : Pair A B C)
    (hr : 0<r) (ha : closedBall 0 r ⊆ A) (hb : closedBall 0 r ⊆ B)
    (hc : closedBall 0 r ⊆ C) (hR : C ⊆ closedBall 0 R)
    (hp : Touch C ω.1 p) :
    r^n*loss A B C ω.1 ≤ 2*power C ω-power A ω-power B ω +
      R^n*(2*penalty n)*(supVal A p-1)^2 := by
  obtain ⟨hu,h₁,h₂,he⟩ := ray_compare h hp
  refine power_bound hn hr (sphere_lower h.a h.a0 hr ha ω)
    (sphere_lower h.b h.b0 hr hb ω) (sphere_lower h.c h.c0 hr hc ω)
    ?_ hu h₁ h₂ (loss_pos h hp) he
  simpa only [div_one] using reach_bound h.c h.c0 hR zero_lt_one
    (show 1≤‖ω.1‖ by rw [norm_eq_of_mem_sphere])

theorem loss_global {f : Dir n → ℝ} (hn : 0<n) (h : Pair A B C)
    (hr : 0<r) (ha : closedBall 0 r ⊆ A) (hb : closedBall 0 r ⊆ B)
    (hc : closedBall 0 r ⊆ C) (hR : 0<R) (hR' : C ⊆ closedBall 0 R)
    (ha' : 1 ≤ volume.real A) (hb' : 1 ≤ volume.real B)
    (hd : volume.real C-1 ≤ D*δ^2)
    (hi : Integrable f (σ n))
    (hf : ∀ᵐ ω ∂σ n, (supVal A (nu C 0 ω)-1)^2 ≤ f ω)
    (he : (∫ ω, f ω ∂σ n) ≤ L*δ^2) :
    (∫ ω : Dir n, loss A B C ω.1 ∂σ n) ≤
      ((2*n*D+R^n*(2*penalty n)*L)/r^n)*δ^2 := by
  obtain ⟨h₁,he₁⟩ := power_mass hn h.a h.a0
  obtain ⟨h₂,he₂⟩ := power_mass hn h.b h.b0
  obtain ⟨h₃,he₃⟩ := power_mass hn h.c h.c0
  let m := R^n*(2*penalty n)
  have hm : 0≤m := mul_nonneg (pow_nonneg hR.le _) (mul_nonneg (by norm_num) (penalty_nn n))
  have hu : (∫ ω : Dir n, r^n*loss A B C ω.1 ∂σ n) ≤
      ∫ ω : Dir n, 2*power C ω-power A ω-power B ω + m*f ω ∂σ n := by
    apply integral_mono_ae ((sphere_loss h).const_mul _)
      ((((h₃.const_mul 2).sub h₁).sub h₂).add (hi.const_mul m))
    filter_upwards [sphere_touch h.c h.c0,hf] with ω hp hω
    exact (loss_power hn h hr ha hb hc hR' hp).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hω hm))
  rw [integral_const_mul,integral_add (f:=fun ω => 2*power C ω-power A ω-power B ω) (((h₃.const_mul 2).sub h₁).sub h₂) (hi.const_mul m),
    integral_const_mul,integral_sub (f:=fun ω => 2*power C ω-power A ω) ((h₃.const_mul 2).sub h₁) h₂,
    integral_sub (h₃.const_mul 2) h₁,integral_const_mul,he₁,he₂,he₃] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hr n),mul_comm _ (r^n)]
  have hn' : 0≤(n:ℝ) := by positivity
  change _ ≤ (2*n*D+m*L)*δ^2
  linarith only [hu,mul_le_mul_of_nonneg_left he hm,mul_le_mul_of_nonneg_right ha' hn',
    mul_le_mul_of_nonneg_right hb' hn',mul_le_mul_of_nonneg_right hd hn']

end Planar.OP
