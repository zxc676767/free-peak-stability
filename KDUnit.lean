import KDCovers
import KAMap
import KGMix

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KG KA
variable {A B : Set E}

def upper (P : KG.Profile A) (r : ℝ) := fun x => r*P.hi x
def lower (P : KG.Profile A) (r : ℝ) := fun x => r*P.lo x
def size (P : KG.Profile A) (r : ℝ) := fun x => upper P r x + lower P r x

theorem int_upper (P : KG.Profile A) (r : ℝ) : Integrable (upper P r) μ := P.intHi.const_mul _
theorem int_lower (P : KG.Profile A) (r : ℝ) : Integrable (lower P r) μ := P.intLo.const_mul _
theorem int_size (P : KG.Profile A) (r : ℝ) : Integrable (size P r) μ :=
  (int_upper P r).add (int_lower P r)

theorem size_nn (P : KG.Profile A) (hr : 0 ≤ r) (x : ℝ) (hx : x ∈ I) : 0 ≤ size P r x := by
  unfold size upper lower
  rw [← mul_add]
  exact mul_nonneg hr (by linarith only [P.edge x hx])

theorem int_size_eq (P : KG.Profile A) (r : ℝ) :
    (∫ x, size P r x ∂μ) = r*(volume.real A / P.width) := by
  rw [← P.area,mul_div_cancel_right₀ _ P.pos.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact (mul_add _ _ _).symm

theorem top_curve (P : KG.Profile A) (hr : 0 ≤ r) : ConcaveOn ℝ I (upper P r) :=
  P.concaveHi.smul hr

theorem bottom_curve (P : KG.Profile A) (hr : 0 ≤ r) : ConcaveOn ℝ I (lower P r) :=
  P.concaveLo.smul hr

def theta (P : KG.Profile A) (Q : KG.Profile B) := Q.width/(P.width+Q.width)
def dilation (P : KG.Profile A) (Q : KG.Profile B) := P.width/Q.width
def crossScale (P : KG.Profile A) (Q : KG.Profile B) := P.width*dilation P Q
def midScale (P : KG.Profile A) (Q : KG.Profile B) := 2*P.width^2/(P.width+Q.width)

theorem theta_mem (P : KG.Profile A) (Q : KG.Profile B) : theta P Q ∈ I := by
  have h := P.pos
  have g := Q.pos
  unfold theta
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left h.le)⟩

theorem theta_sub (P : KG.Profile A) (Q : KG.Profile B) :
    1-theta P Q = P.width/(P.width+Q.width) := by
  have hd := add_pos P.pos Q.pos
  unfold theta
  field_simp

theorem mid_pos (P : KG.Profile A) (Q : KG.Profile B) : 0 < midScale P Q := by
  have h := P.pos
  have g := Q.pos
  unfold midScale
  positivity
end Planar.KD
