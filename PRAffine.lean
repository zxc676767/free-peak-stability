import PRSolid
import NDProfile
import BPBase
import CXChords
import BGHom

/-! Rigidity on an arbitrary interval of positive log levels where the
radius is a strictly increasing affine function of transformed time.
The constant multiplying the volume is left free. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref BP
variable {n : ℕ} {s c x y t : ℝ} {f : Space n → ℝ} {J : Set ℝ}

theorem level_solid (h : Law s f) (hx : 0 < x) : Solid (level f x) :=
  ⟨h.level_compact x,h.level_convex x,h.vol_pos hx⟩

theorem nested (h : Law s f) (hxy : x ≤ y) : level f x ⊆ level f y := by
  intro v hv
  obtain ⟨hp,he⟩ := h.level_iff.mp hv
  exact h.level_iff.mpr ⟨hp,he.trans hxy⟩

structure AffineRange (s c : ℝ) (f : Space n → ℝ) (J : Set ℝ) : Prop where
  law : Law s f
  interval : OrdConnected J
  positive : ∀ x ∈ J, 0 < x
  radius : ∀ x ∈ J, 0 < BP.high s c x
  scale : ∃ A : ℝ, ∀ x ∈ J, volume.real (level f x) = (BP.high s c x)^n * A

theorem AffineRange.body (h : AffineRange s c f J) (hx : x ∈ J) :
    Solid (level f x) := level_solid h.law (h.positive _ hx)

theorem AffineRange.ratio (h : AffineRange s c f J) (hx : x ∈ J) (hy : y ∈ J)
    (hxy : x < y) : BP.high s c x / BP.high s c y ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (h.radius _ hx) (h.radius _ hy),
   (div_lt_one (h.radius _ hy)).mpr (add_lt_add_right (T_strict s hxy) c)⟩

theorem AffineRange.vol (h : AffineRange s c f J) (hx : x ∈ J) (hy : y ∈ J) :
    volume.real (level f x) = (BP.high s c x / BP.high s c y)^n * volume.real (level f y) := by
  obtain ⟨A,hA⟩ := h.scale
  rw [hA _ hx,hA _ hy,← mul_assoc,div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ (h.radius _ hy).ne')]

theorem radial_weight {a b : ℝ} (he : a + b = 1)
    (hm : a*T s x + b*T s y = T s t) (hp : 0 < BP.high s c y) :
    b + a * (BP.high s c x / BP.high s c y) = BP.high s c t / BP.high s c y := by
  rw [← mul_div_assoc,add_div' _ _ _ hp.ne']
  congr 1
  unfold BP.high
  linear_combination hm + c*he

theorem AffineRange.pair (h : AffineRange s c f J) (hn : 0 < n)
    (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    ∃ z, level f x = dilate (level f y) z (BP.high s c x / BP.high s c y) := by
  obtain ⟨t,hxt,hty⟩ := exists_between hxy
  have ht : t ∈ J := h.interval.out hx hy ⟨hxt.le,hty.le⟩
  obtain ⟨a,b,ha,hb,he,_,hm⟩ := CX.chord_weights (s:=s) (d:=0) hxt hty
  have ef : b+a=1 := by rw [add_comm,he]
  have hg : b*T s y + a*T s x = T s t := by rw [add_comm,hm]
  refine BG.hom_rigidity hn (h.law.level_compact y) (h.law.level_compact x)
    (h.law.level_compact t) (h.law.level_convex y) (h.law.level_convex x)
    (h.law.level_convex t) (h.body hy).pos (h.body hx).pos hb ha ef
    (h.law.level_mix hb.le ha.le ef hg) (h.ratio hx hy hxy) (h.vol hx hy) ?_
  rw [radial_weight he hm (h.radius _ hy),← h.vol ht hy]

end Planar.PR
