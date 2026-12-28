import BADRay
import HGTransfer
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}

theorem expansion (hn : 0<n) (h : Pair A B C) (hy : PR.Solid Y)
    (he : ∀ p, supVal Y p ≤ (1-a)*supVal A p+a*supVal B p) :
    volume.real (YK.upper C Y)-volume.real C ≤ (1+|2*a-1|)^n*(delta C A+delta C B) := by
  have hu := YK.solid h.c hy
  have hz := interior_mono (YK.left C Y) h.c0
  obtain ⟨iu,eu⟩ := power_mass hn hu hz
  obtain ⟨ic,ec⟩ := power_mass hn h.c h.c0
  have ia := (ic.sub (power_mass hn h.a h.a0).1).abs
  have ib := (ic.sub (power_mass hn h.b h.b0).1).abs
  let D := (1+|2*a-1|)^n
  have hi : (∫ ω, power (YK.upper C Y) ω-power C ω ∂σ n) ≤
      ∫ ω, D*(|power C ω-power A ω|+|power C ω-power B ω|) ∂σ n := by
    apply integral_mono_ae (iu.sub ic) ((ia.add ib).const_mul D)
    filter_upwards [sphere_touch h.c h.c0] with ω hw
    exact radial_gain hn h hy hw (he _)
  erw [integral_sub iu ic,eu,ec,integral_const_mul,integral_add ia ib] at hi
  rw [QC.gap hn h.c h.c0 h.a h.a0,QC.gap hn h.c h.c0 h.b h.b0,←add_div,
    ←mul_div_assoc,le_div_iff₀ (by positivity : 0<(n:ℝ)),sub_mul]
  exact hi

def Enclosed (A B Y : Set (Space n)) (a : ℝ) : Prop :=
  A ∩ B ⊆ Y ∨ ∀ p, supVal Y p ≤ (1-a)*supVal A p+a*supVal B p

theorem level_bound (hn : 0<n) (h : Pair A B C) (hy : PR.Solid Y)
    (ha : volume.real A=1) (he : Enclosed A B Y a) :
    delta Y C ≤ |volume.real Y-1| + 3*((1+|2*a-1|)^n*(delta C A+delta C B)) := by
  have hi := delta_triangle h.c.compact h.a.compact isCompact_empty
  rw [delta_empty,delta_empty,ha] at hi
  have hl := le_mul_of_one_le_left (add_nonneg (delta_nn C A) (delta_nn C B))
    (one_le_pow₀ (n:=n) (le_add_of_nonneg_right (abs_nonneg (2*a-1))))
  rcases he with he | he
  · have hm := delta_middle hy.compact h.a.compact he
    rw [ha] at hm
    have hx := delta_triangle h.b.compact h.c.compact h.a.compact
    rw [delta_symm B C] at hx
    have hh := delta_triangle hy.compact h.a.compact h.c.compact
    rw [delta_symm A C] at hh
    linarith only [hm,hx,hh,hl,delta_nn C B]
  have hu := (YK.solid h.c hy).compact
  have hh := delta_triangle hy.compact hu h.c.compact
  rw [NA.nested_delta hy.compact hu (YK.right C Y),delta_symm (YK.upper C Y) C,
    NA.nested_delta h.c.compact hu (YK.left C Y)] at hh
  linarith only [hh,expansion hn h hy he,hi,hl,delta_nn C B,neg_le_abs (volume.real Y-1)]

end Planar.BAD
