import LXTests
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

variable {h : ι → Set (Space 2) → ℝ}

structure Data (L : Filter ι) (K : Set (Space 2)) (h : ι → Set (Space 2) → ℝ) : Prop where
  compact : Body K
  unit : volume.real K = 1
  sum : ∀ P Q, Body P → Body Q → ∀ᶠ i in L, h i (P+Q)=h i P+h i Q
  scale : ∀ P, Body P → ∀ t : ℝ, 0≤t → ∀ᶠ i in L, h i (t • P)=t*h i P
  bound : ∀ P, Body P → ∀ R : ℝ, 0≤R → Summand K P R → ∀ b>length K P, ∀ᶠ i in L, |h i P|<b

theorem Data.tilt (hd : Data L K h) (hp : Part K P) (hq : Part K Q)
    (hm : 0<M) (he : length K P=M) (ht : 0<t) (ha : 0<a) :
    ∀ᶠ i in L, 2*M*((h i P - M)+t*h i Q) ≤
      2*t*cross K P Q + t^2*length K Q^2 + 2*M*a := by
  obtain ⟨R,hR,htest⟩ := test_sum hd.compact hp hq ht.le
  have hl := expand hd.compact hd.unit hp.1 hq.1 ht.le
  rw [he] at hl
  filter_upwards [hd.bound _ (hp.1.add (hq.1.smul _)) R hR htest _
    (lt_add_of_pos_right _ ha),hd.sum P _ hp.1 (hq.1.smul t),
    hd.scale Q hq.1 t ht.le] with i hi hi' hi''
  rw [hi',hi''] at hi
  linarith only [hl,sq_nonneg (M-length K (P+t • Q)),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi.le) hm.le]

theorem Data.upper (hd : Data L K h) (hp : Part K P) (hq : Part K Q)
    (hm : 0<M) (he : length K P=M) (hl : Tendsto (fun i => h i P) L (𝓝 M))
    (hb : cross K P Q/M < b) :
    ∀ᶠ i in L, h i Q < b := by
  let a := b*M-cross K P Q
  have ha : 0<a := sub_pos.mpr ((div_lt_iff₀ hm).mp hb)
  let t := a/(length K Q^2+1)
  have ht : 0<t := by unfold t;positivity
  have ht' : t*(length K Q^2+1)=a := div_mul_cancel₀ _ (by positivity)
  let u := t*a/(8*M)
  have hu : 0<u := by unfold u;positivity
  have hu' : u*(8*M)=t*a := div_mul_cancel₀ _ (by positivity)
  have hv : t^2*length K Q^2 < t*a := by
    linarith only [mul_pos ht ht,congrArg (fun z => t*z) ht']
  filter_upwards [hd.tilt hp hq hm he ht hu,hl.eventually_const_lt
    (sub_lt_self M hu)] with i hi hi'
  apply lt_of_mul_lt_mul_left _ (mul_nonneg ht.le hm.le)
  change M-u<h i P at hi'
  have hw : t*a=t*(b*M-cross K P Q) := rfl
  linarith only [hi,mul_lt_mul_of_pos_left hi' hm,hu',hw,hv,mul_pos ht ha]

end Planar.LX
