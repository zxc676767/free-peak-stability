import BCSCompact
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCS
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β P C : ℝ}
  {l : ι → Dual (n+1)} {h g m N y : ι → ℝ} {x : Space (n+1)}


def weighted (l : ι → Dual (n+1)) (h m : ι → ℝ) :
    (ℝ × Space (n+1)) →ₗ[ℝ] (ι → ℝ) where
  toFun p := m * shift l h p.1 p.2
  map_add' p q := by
    ext i
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,Pi.mul_apply,shift,map_add]
    ring
  map_smul' r p := by
    ext i
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,Pi.mul_apply,shift,map_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem cost_weighted (hm : ∀ i, 0≤m i) (P : ℝ) (N y : ι → ℝ) :
    cost P N 1 (m*y)=cost P N m y := by
  apply Finset.sum_congr rfl
  intro i _
  have he (u : ℝ) : max (m i*u) 0=m i*max u 0 := by
    rcases le_total u 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hm i) h),mul_zero]
    rw [max_eq_left h,max_eq_left (mul_nonneg (hm i) h)]
  simp only [charge,Pi.one_apply,one_mul,Pi.mul_apply,←mul_neg,he]
  ring

theorem residual_minimum (hp : 0<P) (hn : ∀ i, 0<N i) (hm : ∀ i, 0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    ∃ (β : ℝ) (x : Space (n+1)), ∀ b u,
      cost P N m (g-shift l h β x) ≤ cost P N m (g-shift l h b u) := by
  obtain ⟨y,⟨⟨β,x⟩,he⟩,hy⟩ := base_minimum hp hn (LinearMap.range (weighted l h m)) (m*g)
  change m*shift l h β x = m*g-y at he
  have h₁ : m*(g-shift l h β x)=y := by rw [mul_sub,he,sub_sub_cancel]
  refine ⟨β,x,?_⟩
  intro b u
  rw [←cost_weighted hm,←cost_weighted hm,h₁]
  apply hy
  refine ⟨(b,u),?_⟩
  rw [mul_sub,sub_sub_cancel]
  rfl

end Planar.BCS
