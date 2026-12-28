import PCPolar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OP
variable {P : Dual n → ℝ} {d : ℝ}

theorem clipped_power (hn : 0<n) (ha : PR.Solid A) (h₀ : 0∈interior A)
    (hr : 0<r) (hB : closedBall 0 r⊆A)
    {ω : Dir n} {p : Dual n} (hp : Touch A ω.1 p) (P : Dual n → ℝ) :
    let u := power A ω-power (trimmed A P) ω
    0≤u ∧ min (1/2) (1-P p)*r^n ≤ u := by
  obtain ⟨hw,h₁⟩ := trimmed_body ha h₀ P
  obtain ⟨hρ,hx⟩ := ray hw h₁ hp.nz
  have h₂ := (ray ha h₀ hp.nz).1
  have hu := sup_mem ha hx.1 p
  have hv : p (reach (trimmed A P) ω.1 • ω.1)≤max (1/2) (P p) :=
    mem_iInter.mp (mem_iInter.mp hx.2 p) hp.support
  let q := reach (trimmed A P) ω.1/reach A ω.1
  have he : p (reach (trimmed A P) ω.1 • ω.1)=q := by
    rw [map_smul,smul_eq_mul,hp.eq]
    unfold q reach
    rw [div_inv_eq_mul]
  rw [he,hp.support] at hu
  rw [he] at hv
  have hq : 0<q := div_pos hρ h₂
  have hh : min (1/2) (1-P p) ≤ 1-q := by
    rcases le_max_iff.mp hv with h|h
    · exact (min_le_left _ _).trans (by linarith only [h])
    exact (min_le_right _ _).trans (sub_le_sub_left h _)
  have h₃ := sub_le_sub_left (pow_le_of_le_one hq.le hu hn.ne') (1:ℝ)
  have hi : 0≤1-q^n := (sub_nonneg.mpr hu).trans h₃
  have ht : (1-q^n)*reach A ω.1^n=power A ω-power (trimmed A P) ω := by
    rw [sub_mul,one_mul,←mul_pow]
    unfold q power
    rw [div_mul_cancel₀ _ h₂.ne']
  dsimp only
  rw [←ht]
  exact ⟨mul_nonneg hi (by positivity),
    mul_le_mul (hh.trans h₃) (pow_le_pow_left₀ hr.le (sphere_lower ha h₀ hr hB ω) _)
      (by positivity) hi⟩

def charge (A : Set (Space n)) (P : Dual n → ℝ) (d r : ℝ) (ω : Dir n) :=
  |power A ω-power (trimmed A P) ω|/(d*r^n)

theorem charge_bound (hn : 0<n) (ha : PR.Solid A) (h₀ : 0∈interior A)
    (hr : 0<r) (hB : closedBall 0 r⊆A) (hd : 0<d)
    (hP : ∀ x∈B, ∀ p : Dual n, p x≤P p) :
    Integrable (charge A P d r) (σ n) ∧
    (∫ ω, charge A P d r ω ∂σ n) ≤ delta A B/d * ((n:ℝ)/r^n) ∧
    ∀ᵐ ω ∂σ n, supVal A (nu A 0 ω)=1 ∧
      min (1/2) (1-P (nu A 0 ω))≤d*charge A P d r ω := by
  obtain ⟨hi,hu⟩ := trimmed_cost hn ha h₀ hP
  refine ⟨hi.abs.div_const _,?_,?_⟩
  · unfold charge
    rw [integral_div,div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hu
    filter_upwards [sphere_touch ha h₀] with ω hp
    exact abs_of_nonneg (clipped_power hn ha h₀ hr hB hp P).1
  filter_upwards [sphere_touch ha h₀] with ω hp
  refine ⟨hp.support,?_⟩
  rw [charge,mul_comm d (r^n),←div_div,mul_div_cancel₀ _ hd.ne',
    le_div_iff₀ (by positivity)]
  exact (clipped_power hn ha h₀ hr hB hp P).2.trans (le_abs_self _)

end Planar.PC