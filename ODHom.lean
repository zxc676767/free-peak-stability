import ODSlices
import OQObserve
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

variable {α : ℕ → ℝ} {d : ℝ} {x : Space 2} {u : ℕ → Space 2}

theorem base_sweep (hg : closeTo K G) :
    Sweep (fun j => supVal (G j).body) (supVal K.body) := by
  refine ⟨fun j => sup_cont (G j).hk,fun j p _ hr => OC.sup_smul (solid (G j)) p hr,?_⟩
  intro l hl q p hq
  have h : OQ.Near K.body (fun j => (G (l j)).body) := by
    unfold closeTo at hg
    exact hg.comp hl.tendsto_atTop
  exact OQ.Near.support_limit (solid K) (fun _ => solid _) h hq

def adapted (G : ℕ → Profile₂) (δ α : ℕ → ℝ) (u : ℕ → Space 2)
    (a : ℕ → Dual 2 → ℝ) (j : ℕ) (p : Dual 2) :=
  α j*supVal (G j).body p+(1+δ j*α j)*a j p+p (u j)

theorem adapt (hg : closeTo K G) (ht : Tendsto δ atTop (𝓝 0))
    (ha : Sweep a U) (hd : Tendsto α atTop (𝓝 d)) (hx : Tendsto u atTop (𝓝 x)) :
    Sweep (adapted G δ α u a) (fun p => d*supVal K.body p+U p+p x) := by
  have hh := base_sweep hg
  refine ⟨?_,?_,?_⟩
  · intro j
    have h₁ := hh.1 j
    have h₂ := ha.1 j
    unfold adapted
    fun_prop
  · intro j p r hr
    rw [adapted,adapted,OC.sup_smul (solid _) p hr,ha.2.1 j p _ hr,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  intro l hl q p hq
  have hv := hl.tendsto_atTop
  have h₁ := (hd.comp hv).mul (hh.2.2 l hl q p hq)
  have h₂ := ((((ht.comp hv).mul (hd.comp hv)).const_add 1).mul (ha.2.2 l hl q p hq))
  rw [zero_mul,add_zero,one_mul] at h₂
  exact (h₁.add h₂).add (OA.apply_limit hq (hx.comp hv))

end Planar.OD
