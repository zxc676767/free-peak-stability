import YLResult
import QDResult
import OUAll
import NAGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

variable {q : Space n → ℝ}

theorem shape (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : Law s q) (hm : BL.mean q = Center.mu n s) :
    ∃ W z a, 0∈W ∧ YL.Shape s f q W z a := by
  obtain ⟨z,K,hK,h₀,_,he⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,hm⟩
  let u := Real.log (M q/M f)
  let r := Real.exp (-s*u)
  have hr : 0<r := Real.exp_pos _
  have hp := hg.M_eq.1
  have hh (y : ℝ) : M f*Real.exp (-y)=M q*Real.exp (-(u+y)) := by
    rw [neg_add,Real.exp_add,←mul_assoc,Real.exp_neg u,
      show Real.exp u=M q/M f from Real.exp_log (div_pos hp hf.M_eq.1),
      inv_div,mul_div_cancel₀ _ hp.ne']
  have hT (y : ℝ) : (T s y+T (-s) u)*r=T s (u+y) := by
    unfold r
    rw [LB.shift_add]
    ring
  refine ⟨shell K 0 r,z,T (-s) u,?_,QB.shell_body hK hr _,?_,?_⟩
  · exact ⟨0,h₀,by simp⟩
  · intro y hy
    have ht := (mul_pos hy hr).trans_eq (hT y)
    have hu := (T_strict s).lt_iff_lt.mp ((T_zero s).trans_lt ht)
    rw [YL.compose,smul_zero,add_zero,hT]
    ext w
    change M f*Real.exp (-y)≤q w ↔ _
    rw [hh,show q w=TD.gauge s (M q) K z w from congrFun he w]
    exact TD.level_gauge hp hK h₀ hu
  intro y hy
  have ht := (hT y).symm.trans_le (mul_nonpos_of_nonpos_of_nonneg hy hr.le)
  have hu := (T_strict s).le_iff_le.mp (ht.trans_eq (T_zero s).symm)
  apply XU.peak hn hg hK h₀ he
  rw [hh]
  exact le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hu))


def adjust (s : ℝ) (f g : Space n → ℝ) (y : ℝ) :=
  (T s y)⁻¹ • HI.slice g (M f) y

def scale (s a y : ℝ) := (T s y)⁻¹*(T s y+a)

theorem scale_eq (s a : ℝ) (hy : 0<y) :
    scale s a y = 1+a*(T s y)⁻¹ := by
  rw [scale,mul_add,inv_mul_cancel₀ (T_pos s hy).ne',mul_comm _ a]

theorem norm_shape (h : YL.Shape s f g W x a) (hy : 0<y)
    (hp : 0<volume.real (adjust s f g y)) :
    0<scale s a y ∧ adjust s f g y =
      shell W ((T s y)⁻¹ • x) (scale s a y) := by
  have ht := inv_pos.mpr (T_pos s hy)
  have ha : 0<T s y+a := by
    by_contra! hh
    rw [adjust, NI.smul_volume _ ht.le,h.null _ hh,mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨mul_pos ht ha,?_⟩
  rw [adjust,h.slices _ ha,← XU.origin_shell,YL.compose,zero_add]
  rfl

def ratio (s a y t : ℝ) :=
  if 0<scale s a y / scale s a t then scale s a y / scale s a t else 1

theorem ratio_pos (s a y t : ℝ) : 0<ratio s a y t := by
  unfold ratio
  split
  · assumption
  exact zero_lt_one

def factor (s y t κ : ℝ) := (T s y)⁻¹-κ*(T s t)⁻¹

theorem transfer (hh : YL.Shape s f g W x a) (hy : 0<y) (ht : 0<t)
    (hp : 0<volume.real (adjust s f g y)) (hq : 0<volume.real (adjust s f g t))
    (he : r = ratio s a y t) :
    adjust s f g y = shell (adjust s f g t) (factor s y t r • x) r ∧
    IsCompact (adjust s f g y) ∧ r-1=a*factor s y t r := by
  obtain ⟨h₁,h₁'⟩ := norm_shape hh hy hp
  obtain ⟨h₂,h₂'⟩ := norm_shape hh ht hq
  rw [ratio,if_pos (div_pos h₁ h₂)] at he
  have hk : r*scale s a t=scale s a y := by rw [he,div_mul_cancel₀ _ h₂.ne']
  rw [h₁',h₂',YL.compose,hk,factor,smul_smul,sub_smul,sub_add_cancel]
  refine ⟨rfl,(QB.shell_body hh.body h₁ _).compact,?_⟩
  rw [scale_eq s a ht,scale_eq s a hy] at hk
  linarith only [hk]

end Planar.BBZ

