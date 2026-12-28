import JGTVPair
import OUAll
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open JGTV

/-- Divide by the exact volume radius, retaining an arbitrary vertex. -/
def chart (A : Set (Space n)) (z : Space n) :=
  shell A (-(volRadius A)⁻¹ • z) (volRadius A)⁻¹

theorem unchart (ha : PR.Solid A) (z : Space n) :
    shell (chart A z) z (volRadius A)=A := by
  have hr := vol_pos ha
  unfold chart shell
  rw [image_image]
  have he : (fun x : Space n => z+volRadius A •
      ((-(volRadius A)⁻¹) • z + (volRadius A)⁻¹ • x)) = id := by
    funext x
    rw [smul_add,neg_smul,smul_neg,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne']
    simp
  rw [he,image_id]

theorem chart_vol (hn : 0<n) (ha : PR.Solid A) (z : Space n) :
    volume.real (chart A z)=1 := by
  rw [chart,shell_vol _ _ (inv_pos.mpr (vol_pos ha)).le,inv_pow,volRadius,one_div,
    Real.rpow_inv_natCast_pow ha.pos.le hn.ne',inv_mul_cancel₀ ha.pos.ne']

theorem chart_compact (ha : PR.Solid A) (z : Space n) : IsCompact (chart A z) :=
  shell_compact ha _ _

theorem good_level (hf : Law s f) (hg : Law s g) (hW : PR.Solid K) (hz : 0∈K)
    (he : g=TD.gauge s (M g) K z) (hm : M₀≤M f) (h₁ : 0<M₀) (hl : 0<l)
    (hr : ∀ y∈Ioo (1:ℝ) 4, l≤volRadius (level f y))
    (ha : 1≤a) (ha' : a≤3) :
    ∃ y∈Ioo a (a+1), ∃ A, SameRay K A ∧
      delta (chart (level f y) z) A ≤ (2*tv f g)/(l^n*(M₀*Real.exp (-4))) := by
  obtain ⟨y,hy,hne,hgap⟩ := HI.good hf.M_eq.1 hf hg a
  have hi : y∈Ioo (1:ℝ) 4 := ⟨ha.trans_lt hy.1,by linarith only [ha',hy.2]⟩
  have hL : PR.Solid (level f y) :=
    ⟨hf.level_compact y,hf.level_convex y,hf.vol_pos (zero_lt_one.trans hi.1)⟩
  obtain ⟨A,hA,hh⟩ := aligned hf hg hW hz he hne (vol_pos hL)
  refine ⟨y,hy,A,hA,?_⟩
  change delta (level f y) _ * _ ≤ _ at hgap
  have eq : delta (level f y) (shell A z (volRadius (level f y))) =
      volRadius (level f y)^n * delta (chart (level f y) z) A := by
    simpa only [unchart hL z] using delta_shell (chart (level f y) z) A z (vol_pos hL)
  rw [hh,eq] at hgap
  rw [le_div_iff₀ (by positivity),←mul_assoc,mul_comm (delta _ _)]
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hr y hi) _) (delta_nn ..))
    (mul_le_mul hm (Real.exp_le_exp.mpr (by linarith only [ha'])) (Real.exp_pos _).le hf.M_eq.1.le)
    (by positivity) (mul_nonneg (pow_nonneg (vol_pos hL).le _) (delta_nn ..))).trans hgap

end Planar.PC