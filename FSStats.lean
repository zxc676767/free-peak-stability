import FSBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

theorem stats {f : Space 1 → ℝ} (hf : Law s f) (hs : 0 < 1+s)
    (hr : MT.Adm (BP.interval s) R) (ht : MT.Adm (BP.interval s) S)
    (he : ∀ t ∈ BP.interval s, R t + S t = radius s f t) :
    raw s R 0 + raw s S 0 = 1 ∧ bias s R + bias s S = (1+s)*(1/(1+s) - BL.mean f) ∧
      cost s R + cost s S + (1+s)*(1/(1+s)-BL.mean f)^2 = (1+s)*V.errorV s f := by
  have h₀ : moment 1 ((R+S) ∘ T s) 0 = 1 := by
    refine Eq.trans ?_ (pR_mass hf one_pos).2
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [pow_zero,mul_one,pR,Function.comp_apply,Pi.add_apply,he _ (PR.time_mem s hy)]
  have hp : BL.ProfileOf f ((R+S) ∘ T s) := by
    intro y hy
    rw [h₀,div_one,Function.comp_apply,Pi.add_apply,he _ (PR.time_mem s hy),radius_power hf one_pos,K_T]
  obtain ⟨hm,hv⟩ := BL.moments hf one_pos (one hs) hp
  have hc (i : ℕ) (hi : i ≤ 2) : moment 1 ((R+S) ∘ T s) i = raw s R i + raw s S i := by
    rw [← raw_eq]
    simp only [raw,Pi.add_apply,add_mul]
    exact integral_add (adm_int hr hs hi) (adm_int ht hs hi)
  rw [avg,h₀,div_one,hc 1 (by decide)] at hm
  rw [BP.var,avg,h₀,div_one,div_one,hc 1 (by decide),hc 2 le_rfl] at hv
  rw [hc 0 (by decide)] at h₀
  rw [hm,V.errorV,hv]
  refine ⟨h₀,?_,?_⟩
  · unfold bias
    rw [show raw s S 0 = 1-raw s R 0 by linarith only [h₀]]
    field_simp
    ring
  simp [sigma2,cost]
  rw [show raw s S 0 = 1-raw s R 0 by linarith only [h₀]]
  field_simp
  ring

end Planar.FS
