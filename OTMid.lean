import ORTilt
import OPAsymptote
import LWRoot

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension
variable {n : ℕ} {S T : Set (Space n)} {κ α β : ℝ}

def midConstant (n : ℕ) (κ : ℝ) := (n:ℝ)*(1+1/(2*κ))^(n-1)/κ

theorem midConstant_pos (hn : 0<n) (hk : 0<κ) : 0<midConstant n κ := by
  unfold midConstant
  positivity

private theorem divided_le (n : ℕ) {x D : ℝ} (hx : 1≤x) (hd : x≤D) :
    OP.divided n x 1 ≤ OP.divided n D D := by
  have hp := hx.trans hd
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hv : 0≤OP.divided n D D := by
      rw [OP.divided_diag]
      exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hp) _)
    rw [OP.divided,OP.divided,one_mul]
    exact add_le_add (pow_le_pow_left₀ (zero_le_one.trans hx) hd _)
      (ih.trans (le_mul_of_one_le_left hv hp))

/-- A weighted cap with one shortened endpoint controls the volume
radius at the ordinary midpoint, uniformly for interior weights. -/
theorem mid_radius (hn : 0<n) (hS : PR.Solid S) (hT : PR.Solid T)
    (h₁ : volume.real S=1) (h₂ : volume.real T=1)
    (hk : 0<κ) (ha : κ≤α) (ha' : α≤1-κ) (hb : 1/2≤β)
    (hc : volume.real (ON.segment S (β • T) α) ≤ 1) :
    κ*(LW.rad (JS.mix S T (1/2))-1) ≤ α*(1-β) := by
  have hα : α∈Ioo (0:ℝ) 1 := ⟨hk.trans_le ha,by linarith only [ha',hk]⟩
  have hβ : 0<β := by linarith only [hb]
  let L := OR.lam 1 β α
  let t := OR.tilt 1 β α
  have hL : 0<L := OR.lam_pos zero_lt_one hβ hα
  have ht : t∈Icc (0:ℝ) 1 := Ioo_subset_Icc_self (OR.tilt_mem zero_lt_one hβ hα)
  have hm := OR.tilt_segment S T zero_lt_one hβ hα
  rw [one_smul] at hm
  have hz : ON.segment S T t = JS.mix T S t := by rw [ON.segment,JS.mix,add_comm]
  rw [hm,NI.smul_volume _ hL.le,hz] at hc
  have hq : L*LW.rad (JS.mix T S t)≤1 := by
    apply le_of_not_gt
    intro hh
    have hu := one_lt_pow₀ hh hn.ne'
    rw [mul_pow,LW.rad_pow _ hn] at hu
    exact not_lt.mpr hc hu
  have ht' : L*t=α*β := mul_div_cancel₀ _ hL.ne'
  have hL' : L=1-α+α*β := by unfold L OR.lam;ring
  have hk' : κ≤L*(2*min t (1-t)) := by
    rcases le_total t (1-t) with h|h
    · rw [min_eq_left h]
      linarith only [ht',ha,mul_le_mul_of_nonneg_left hb hα.1.le]
    rw [min_eq_right h]
    linarith only [ht',hL',ha',hk]
  have hmid : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hpos := sub_nonneg.mpr (LW.mid_one hn hT hS h₂ h₁ hmid)
  have hu := mul_le_mul_of_nonneg_left (LW.root_all hn hT hS h₂ h₁ ht) hL.le
  rw [←mul_assoc] at hu
  rw [LW.mix_comm S T,show (1-1/2:ℝ)=1/2 by norm_num]
  exact (mul_le_mul_of_nonneg_right hk' hpos).trans
    (hu.trans (by linarith only [hq,hL']))

/-- Quantitative control of the unshortened midpoint. -/
theorem mid_bound (hn : 0<n) (hS : PR.Solid S) (hT : PR.Solid T)
    (h₁ : volume.real S=1) (h₂ : volume.real T=1)
    (hk : 0<κ) (ha : κ≤α) (ha' : α≤1-κ) (hb : 1/2≤β) (hb' : β≤1)
    (hc : volume.real (ON.segment S (β • T) α) ≤ 1) :
    volume.real (JS.mix S T (1/2))-1 ≤ midConstant n κ*(1-β) := by
  let X := JS.mix S T (1/2)
  let D := 1+1/(2*κ)
  have hD : 0<D := by unfold D; positivity
  have hm : 1≤LW.rad X := LW.mid_one hn hS hT h₁ h₂ (by constructor <;> norm_num)
  have hr : LW.rad X-1≤(1-β)/κ := by
    rw [le_div_iff₀' hk]
    exact (mid_radius hn hS hT h₁ h₂ hk ha ha' hb hc).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hb') (by linarith only [ha',hk]))
  have hu : LW.rad X≤D := by
    have hs := div_le_div_of_nonneg_right (show 1-β≤1/2 by linarith only [hb]) hk.le
    rw [div_div] at hs
    unfold D
    linarith only [hr,hs]
  have hd := divided_le n hm hu
  rw [OP.divided_diag] at hd
  change volume.real X-1 ≤ _
  rw [←LW.rad_pow X hn,←one_pow n,OP.divided_eq]
  exact (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hm)).trans
    ((mul_le_mul_of_nonneg_right hr (by positivity : 0≤(n:ℝ)*D^(n-1))).trans_eq
      (by unfold D midConstant;ring))

end Planar.OT