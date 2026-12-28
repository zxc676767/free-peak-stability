import PCNormal
import PCExtract
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OP OQ
variable {S H J : ℕ → Set (Space n)} {d k q₀ : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {x : Space n} {α β : ℝ}


theorem compact_parameters (hd : ∀ j, 0<d j) (k : ℕ → ℝ) (Z : ℕ → Space n) :
    ∃ (p : ℕ → ℕ) (q : ℕ → ℝ) (α β : ℝ) (x : Space n),
      StrictMono p ∧ (∀ j, 0<q j) ∧ α+|β|+‖x‖=1 ∧
      Tendsto (fun j => d (p j)/q j) atTop (𝓝 α) ∧
      Tendsto (fun j => (1-k (p j))/q j) atTop (𝓝 β) ∧
      Tendsto (fun j => (q j)⁻¹ • Z (p j)) atTop (𝓝 x) := by
  let L := fun j => d j + |1-k j| + ‖Z j‖
  have hp (j) : 0<L j := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hd j) (abs_nonneg _)) (norm_nonneg _)
  let b := fun j => (1-k j)/L j
  let z := fun j => (L j)⁻¹ • Z j
  have he (j) : d j/L j + |b j| + ‖z j‖=1 := by
    unfold b z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp j)),abs_div,
      abs_of_pos (hp j),inv_mul_eq_div,←add_div,←add_div,div_self (hp j).ne']
  have hc := (isCompact_closedBall (0:ℝ) 1).prod (isCompact_closedBall (0:Space n) 1)
  obtain ⟨⟨β,x⟩,_,p,hp',ht⟩ := hc.tendsto_subseq (x:=fun j => (b j,z j)) (by
    intro j
    have h := he j
    constructor <;> simp only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] <;>
      linarith only [h,norm_nonneg (z j),abs_nonneg (b j),div_pos (hd j) (hp j)])
  have h₁ : Tendsto (fun j => b (p j)) atTop (𝓝 β) := (continuous_fst.tendsto _).comp ht
  have h₂ : Tendsto (fun j => z (p j)) atTop (𝓝 x) := (continuous_snd.tendsto _).comp ht
  refine ⟨p,L ∘ p,1-|β|-‖x‖,β,x,hp',fun _ => hp _,by ring,?_,h₁,h₂⟩
  refine (((tendsto_const_nhds (x:=(1:ℝ))).sub h₁.abs).sub h₂.norm).congr'
    (Eventually.of_forall fun j => ?_)
  dsimp only [Function.comp_apply]
  linarith only [he (p j)]

def Nonaffine (K : Set (Space n)) (F : Dir n → ℝ) :=
  ¬∃ (b : ℝ) (x : Space n), ∀ᵐ ω ∂σ n, F ω=b+nu K 0 ω x

theorem Nonaffine.independent (hf : Nonaffine K F)
    (hn : 0<n) (hK : PR.Solid K) (hz : 0∈interior K)
    (he : α+|β|+‖x‖=1) (hh : ∀ᵐ ω ∂σ n, α*F ω+β-nu K 0 ω x=0) : False := by
  by_cases h : α=0
  · have hc : ∀ᵐ ω ∂σ n, nu K 0 ω x=β := by
      filter_upwards [hh] with ω hω
      rw [h,zero_mul,zero_add] at hω
      exact (sub_eq_zero.mp hω).symm
    obtain ⟨h₁,h₂⟩ := constant_normal hn hK hz hc
    simp [h,h₁,h₂] at he
  refine hf ⟨-β/α,α⁻¹ • x,?_⟩
  filter_upwards [hh] with ω hω
  rw [map_smul,smul_eq_mul]
  rw [←div_eq_inv_mul,←add_div,eq_div_iff h]
  linarith only [hω]

end Planar.PC