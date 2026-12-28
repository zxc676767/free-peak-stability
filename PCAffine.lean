import PCCompact
import OUQuadratic
import ORAttain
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

variable {Y : Set (Space (m+2))} {L₀ : Dir (m+2) → ℝ}
theorem path_translate (ha : PR.Solid A) (hb : PR.Solid B) (z : Space n) :
    path A (NJ.center B z)=path A B := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Icc_infinite (by norm_num : (0:ℝ)<1)).mono
  intro t ht
  have hb' := center_body hb z
  have he : ON.segment A (NJ.center B z) t=NJ.center (ON.segment A B t) (t • z) := by
    apply eq_support (OQ.stable ha hb' ht) (center_body (OQ.stable ha hb ht) _)
    intro p
    rw [support ha hb' ht,center_sup (OQ.stable ha hb ht),support ha hb ht,
      center_sup hb,map_smul,smul_eq_mul]
    ring
  change (path A (NJ.center B z)).eval t=(path A B).eval t
  rw [OQ.value ha hb' ht,OQ.value ha hb ht,he,center_vol]

theorem affine_zero (hy : PR.Solid Y) (ha : 0<a) (hb : 0<b) (z : Space (m+2)) :
    Q Y (a • Y) (NJ.center (b • Y) z)=0 := by
  have hh := solid_scaled hy hb
  rw [OU.radial_energy hy (center_body hh z) ha,path_translate hy hh,
    ←OU.radial_energy hy hh hb]
  have hi : OQ.mid (b • Y) (b • Y) = b • Y :=
    mix_self hh (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num)
  rw [Q,linear,quadratic,hi]
  ring

theorem positive_nonaffine {E : ℝ} (hy : PR.Solid Y) (hz : 0∈interior Y)
    (he : Moving Y 0 2 L₀ E) (hE : 0<E) : Nonaffine Y L₀ := by
  rintro ⟨b,x,hb⟩
  let a := |b|+1
  have ha : 0<a := by unfold a; positivity
  have hc : 0<a+b := by unfold a; linarith only [neg_le_abs b]
  have h₁ := solid_scaled hy ha
  have h₂ := solid_scaled hy hc
  have h₃ := center_body h₂ (-x)
  obtain ⟨ε,hε,hd⟩ := he _ (half_lt_self hE)
  have hr : error 2 Y (a • Y) (NJ.center ((a+b) • Y) (-x)) 0 1 L₀=0 := by
    unfold error
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb,OP.sphere_touch hy hz] with ω hω hv
    rw [OQ.loss,center_sup h₂,sup_scaled hy ha,sup_scaled hy hc,hv.support,map_neg,hω]
    simp only [mul_one,div_one]
    rw [show a+b- -nu Y 0 ω x-a-(b+nu Y 0 ω x)=0 by ring,abs_zero]
    norm_num
  have hh := hd Y _ _ hy h₁ h₃ hz (by simpa only [hausdorffDist_self_zero] using hε)
    (hr.trans_lt hε)
  rw [affine_zero hy ha hc] at hh
  exact not_le_of_gt (half_pos hE) hh

end Planar.PC