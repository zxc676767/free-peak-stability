import PCOne
import PCCompact
import ORCentering
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ
variable {S H J : ℕ → Set (Space n)} {d k q₀ : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {x : Space n} {α β : ℝ}

theorem undo_gap (A B : Set (Space n)) (z : Space n) (hk : 0<r) :
    delta B (shell A (-(r⁻¹ • z)) r⁻¹)=r⁻¹^n*delta A (shell B z r) := by
  rw [delta_symm,← delta_shell _ _ (-(r⁻¹ • z)) (inv_pos.mpr hk)]
  have h : shell (shell B z r) (-(r⁻¹ • z)) r⁻¹ = B := by
    unfold shell
    rw [image_image]
    have he : (fun y : Space n => -(r⁻¹ • z)+r⁻¹ • (z+r • y))=id := by
      funext y
      rw [smul_add,inv_smul_smul₀ hk.ne',neg_add_cancel_left]
      rfl
    rw [he,image_id]
  rw [h]

/-- Two traces with the same non-affine limit preclude o(d) matching
even by freely translated and dilated copies of the other section. -/
theorem cannot_match [Nontrivial (Space n)]
    (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S)
    (hv : ∀ j, PR.Solid (H j)) (hh : Near K H)
    (hf : Good 2 F) (hi : Nonaffine K F)
    (ht : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F) atTop (𝓝 0))
    (ht' : Tendsto (fun j => error 2 (H j) (H j) (S j) 0 (d j) F) atTop (𝓝 0))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hκ : ∀ j, 0<k j) (hκ' : Tendsto k atTop (𝓝 1))
    (hδ : Tendsto (fun j => delta (S j) (shell (H j) (Z j) (k j))/d j) atTop (𝓝 0)) :
    False := by
  obtain ⟨p,q,α,β,x,hp,hq,he,hα,hβ,hz⟩ := compact_parameters hd k Z
  have hl := hp.tendsto_atTop
  have hs' : Near K (S ∘ p) := (show Tendsto _ _ _ from hs).comp hl
  have hh' : Near K (H ∘ p) := (show Tendsto _ _ _ from hh).comp hl
  have h₁ := unilateral (Z:=Z ∘ p) hn hk h₀ (fun _ => hu _) hs' (fun _ => hv _) hf
    (ht.comp hl) (fun i => hd (p i)) (hd'.comp hl)
    (fun i => hκ (p i)) (hκ'.comp hl) (hδ.comp hl) hq hα hβ hz
  have hκ₁ := hκ'.inv₀ one_ne_zero
  rw [inv_one] at hκ₁
  let W := fun j => -((k j)⁻¹ • Z j)
  have hi' : Tendsto (fun j => delta (H j) (shell (S j) (W j) (k j)⁻¹)/d j) atTop (𝓝 0) := by
    have h := (hκ₁.pow n).mul hδ
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [W]
    rw [undo_gap _ _ _ (hκ j),mul_div_assoc]
  have hβ' : Tendsto (fun j => (1-(k (p j))⁻¹)/q j) atTop (𝓝 (-β)) := by
    have h := hβ.neg.mul (hκ₁.comp hl)
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply]
    have := hκ (p j)
    have := hq j
    field_simp
    ring_nf
    simp
  have hz' : Tendsto (fun j => (q j)⁻¹ • W (p j)) atTop (𝓝 (-x)) := by
    have h := ((hκ₁.comp hl).smul hz).neg
    rw [one_smul] at h
    exact h.congr' (Eventually.of_forall fun j => by
      simp only [Function.comp_apply,W,smul_neg,smul_smul,mul_comm])
  have hf' : Good 2 (-F) := by
    refine ⟨hf.1.neg,fun R => ?_⟩
    simpa only [Pi.neg_apply,abs_neg] using hf.2 R
  have ht'' : Tendsto (fun j => error 2 (H j) (S j) (H j) 0 (d j) (-F)) atTop (𝓝 0) := by
    simp only [err_neg]
    exact ht'
  have h₂ := unilateral (Z:=W ∘ p) hn hk h₀ (fun _ => hv _) hh' (fun _ => hu _) hf'
    (ht''.comp hl) (fun i => hd (p i)) (hd'.comp hl)
    (fun i => inv_pos.mpr (hκ (p i))) (hκ₁.comp hl) (hi'.comp hl) hq hα hβ' hz'
  apply hi.independent hn hk h₀ he
  filter_upwards [h₁,h₂] with ω h₁' h₂'
  rw [Pi.neg_apply,map_neg] at h₂'
  linarith only [h₁',h₂']

end Planar.PC