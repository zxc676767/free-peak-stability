import ZZSlice
import ZZFPrice
import YRParam
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

variable {n : ℕ} {f q : Space n → ℝ}

theorem compose (K : Set (Space n)) (z w : Space n) (u v : ℝ) :
    shell (shell K z u) w v = shell K (w+v • z) (v*u) := by
  simp only [shell,image_image,smul_add,smul_smul,add_assoc]

structure Shape (s : ℝ) (f q : Space n → ℝ) (W : Set (Space n)) (z : Space n) (a : ℝ) : Prop where
  body : PR.Solid W
  slices : ∀ y : ℝ, 0<T s y+a → HI.slice q (M f) y=shell W z (T s y+a)
  null : ∀ y : ℝ, T s y+a≤0 → volume.real (HI.slice q (M f) y)=0

theorem shape (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : Law s q) (hm : BL.mean q = Center.mu n s) :
    ∃ W z a, Shape s f q W z a := by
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
  refine ⟨shell K 0 r,z,T (-s) u,QB.shell_body hK hr _,?_,?_⟩
  · intro y hy
    have ht := (mul_pos hy hr).trans_eq (hT y)
    have hu := (T_strict s).lt_iff_lt.mp ((T_zero s).trans_lt ht)
    rw [compose,smul_zero,add_zero,hT]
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

def scale (s u a y : ℝ) := (ZU.rad s u y)⁻¹*(T s y+a)

theorem scale_eq {u a : ℝ} (s : ℝ) (hu : 0<u) (hy : 0<y) :
    scale s u a y = 1+(a-2*u)*(ZU.rad s u y)⁻¹ := by
  have hp := ZU.rad_pos s hu hy
  unfold scale
  field_simp
  unfold ZU.rad
  ring

theorem Shape.adjust {W : Set (Space (m+2))} {z : Space (m+2)} {a u : ℝ}
    {f q : Space (m+2) → ℝ} (h : Shape s f q W z a) (hu : 0<u) (hy : 0<y)
    (hp : 0<volume.real (ZZ.adjusted s u f q y)) :
    0<scale s u a y ∧ ZZ.adjusted s u f q y =
      shell W ((ZU.rad s u y)⁻¹ • z) (scale s u a y) := by
  have ht := inv_pos.mpr (ZU.rad_pos s hu hy)
  have ha : 0<T s y+a := by
    by_contra! hh
    rw [ZZ.adjusted, NI.smul_volume _ ht.le,h.null _ hh,mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨mul_pos ht ha,?_⟩
  rw [ZZ.adjusted,h.slices _ ha,← XU.origin_shell,compose,zero_add]
  rfl

end Planar.YL
