import PCPair
import ORUnit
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

theorem scaled_chart (hn : 0<n) (ha : PR.Solid A) (ht : 0<t) (z : Space n) :
    chart (t • A) (t • z)=chart A z := by
  have hr : volRadius (t • A)=t*volRadius A := by
    rw [volRadius,NI.smul_volume A ht.le,Real.mul_rpow (pow_nonneg ht.le _) measureReal_nonneg,
      one_div,Real.pow_rpow_inv_natCast ht.le hn.ne',volRadius,one_div]
  have hp := vol_pos ha
  unfold chart BL.shell
  rw [hr,show t • A = (fun y : Space n => t • y) '' A from rfl,image_image]
  have he : (t*volRadius A)⁻¹*t=(volRadius A)⁻¹ := by field_simp
  simp only [smul_smul,neg_mul,he]

theorem link_chart (ha : PR.Solid A) (z p : Space n) :
    delta A (shell B (z-(volRadius A/volRadius B) • p) (volRadius A/volRadius B)) =
      volRadius A^n * delta (chart A z) (chart B p) := by
  rw [←delta_shell _ _ z (vol_pos ha),unchart ha]
  have he : shell (chart B p) z (volRadius A)=
      shell B (z-(volRadius A/volRadius B) • p) (volRadius A/volRadius B) := by
    unfold chart BL.shell
    rw [image_image]
    simp only [smul_add,smul_smul,mul_neg,neg_smul,smul_neg,div_eq_mul_inv,sub_eq_add_neg,add_assoc]
  rw [he]

theorem distinct_charts [Nontrivial (Space n)] {W : ℕ → Space n}
    (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S)
    (hv : ∀ j, PR.Solid (H j)) (hh : Near K H)
    (hf : Good 2 F) (hi : Nonaffine K F)
    (ht : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F) atTop (𝓝 0))
    (ht' : Tendsto (fun j => error 2 (H j) (H j) (S j) 0 (d j) F) atTop (𝓝 0))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hδ : Tendsto (fun j => delta (chart (S j) (Z j)) (chart (H j) (W j))/d j)
      atTop (𝓝 0)) : False := by
  have ha : Tendsto (fun j => volRadius (S j)) atTop (𝓝 (volRadius K)) :=
    (hs.mass hk hu).rpow_const (Or.inl hk.pos.ne')
  have hb : Tendsto (fun j => volRadius (H j)) atTop (𝓝 (volRadius K)) :=
    (hh.mass hk hv).rpow_const (Or.inl hk.pos.ne')
  have hr := ha.div hb (vol_pos hk).ne'
  rw [div_self (vol_pos hk).ne'] at hr
  refine cannot_match (Z:=fun j => Z j-(volRadius (S j)/volRadius (H j)) • W j)
    hn hk h₀ hu hs hv hh hf hi ht ht' hd hd'
    (fun j => div_pos (vol_pos (hu j)) (vol_pos (hv j))) hr ?_
  have hg := (ha.pow n).mul hδ
  rw [mul_zero] at hg
  refine hg.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [link_chart (hu j),mul_div_assoc]

end Planar.PC