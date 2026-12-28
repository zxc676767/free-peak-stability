import LBLaw
import LPCenter

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def vec (z : ℝ) : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z,0]

@[simp] theorem vec0 (z : ℝ) : vec z 0 = z := rfl
@[simp] theorem vec1 (z : ℝ) : vec z 1 = 0 := rfl

def box (u γ t d : ℝ) := LP.move (vec d) (slice u γ t)

theorem mem_box : x∈box u γ t d ↔ x 0 + d ∈ Icc 0 t ∧
    x 1 ∈ Icc 0 (t+γ+(u-1)*(x 0+d)) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [LB.slice] using hx
  intro hx
  exact ⟨x+vec d,by simpa [LB.slice] using hx,add_sub_cancel_right _ _⟩

theorem compactBox (u γ t d : ℝ) : IsCompact (box u γ t d) :=
  (LB.compact ..).image (continuous_id.sub continuous_const)

theorem areaBox (hu : 0<u) (hγ : 0≤γ) (ht : 0≤t) (d : ℝ) :
    volume.real (box u γ t d) = V₀ u*t^2+γ*t := by
  rw [box,LP.move_vol,slice_volume hu hγ ht]

theorem mixBox {α β v w : ℝ} {q z : E} (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1)
    (hq : q ∈ box u c w (a*w)) (hz : z ∈ box u c v (a*v)) :
    α • q + β • z ∈ box u c (α*w+β*v) (a*(α*w+β*v)) := by
  rcases hq with ⟨q,hq,rfl⟩
  rcases hz with ⟨z,hz,rfl⟩
  refine ⟨_,LB.mix ha hb he hq hz,?_⟩
  ext i
  fin_cases i <;> simp
  all_goals ring

structure Angle (u a : ℝ) : Prop where
  hu : 0<u
  ha : 0<a
  hb : 0<1-a

theorem Angle.slope (h : Angle u a) : 0<1+(u-1)*a := by
  linarith only [h.hb,mul_pos h.hu h.ha]

def htFn (u c a : ℝ) (q : E) := max 0 (max (-q 0/a) (max (q 0/(1-a))
  ((q 1-(u-1)*q 0-c)/(1+(u-1)*a))))

theorem htFn_nn (u c a : ℝ) (q : E) : 0 ≤ htFn u c a q := le_max_left _ _

theorem htFn_iff {q : E} (ang : Angle u a) (ht : 0 ≤ t) :
    0 ≤ q 1 ∧ htFn u c a q ≤ t ↔ q ∈ box u c t (a*t) := by
  simp only [htFn,mem_box,mem_Icc,max_le_iff,ht,true_and,div_le_iff₀ ang.ha,
    div_le_iff₀ ang.hb, div_le_iff₀ ang.slope]
  constructor
  · rintro ⟨h,hz,hy,hl⟩
    exact ⟨⟨by linarith,by linarith⟩,h,by linarith⟩
  rintro ⟨⟨h0,hz⟩,h1,hy⟩
  exact ⟨h1,by linarith,by linarith,by linarith⟩

end Planar.NK
