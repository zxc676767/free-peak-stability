import LUResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

/-- Maximal section permitted by a single extrapolation constraint. -/
def erosion (A B : Set (Space n)) (r : ℝ) :=
  {p | ∀ q∈B, r • p + (1-r) • q ∈ A}

def bridge (A B : Set (Space n)) (t : ℝ) : Set (Space n) :=
  if t < 0 then A ∩ erosion A B (1-t)⁻¹
  else if 1<t then erosion B A t⁻¹ else mix B A t

def frac (s u v y : ℝ) := (T s y-T s u)/(T s v-T s u)

def family (s u v : ℝ) (A B : Set (Space n)) (y : ℝ) :=
  if 0<y then bridge A B (frac s u v y) else ∅

theorem erosion_closed (ha : IsCompact A) (B : Set (Space n)) (r : ℝ) :
    IsClosed (erosion A B r) := by
  have he : erosion A B r = ⋂ q∈B, {p | r • p+(1-r) • q ∈ A} := by
    ext p; simp [erosion]
  rw [he]
  exact isClosed_biInter fun q _ => ha.isClosed.preimage
    (show Continuous (fun p : Space n => r • p+(1-r) • q) by fun_prop)

theorem erosion_compact (ha : IsCompact A) (hb : B.Nonempty) (hr : 0<r) :
    IsCompact (erosion A B r) := by
  obtain ⟨q,hq⟩ := hb
  let G := fun p : Space n => r⁻¹ • (p-(1-r) • q)
  refine (ha.image (show Continuous G by unfold G;fun_prop)).of_isClosed_subset
    (erosion_closed ha B r) ?_
  intro p hp
  exact ⟨_,hp q hq,by simp [G,hr.ne']⟩

theorem erosion_convex (ha : Convex ℝ A) (B : Set (Space n)) (r : ℝ) :
    Convex ℝ (erosion A B r) := by
  intro x hx y hy a b h₁ h₂ h₃ z hz
  convert ha (hx z hz) (hy z hz) h₁ h₂ h₃ using 1
  rw [smul_add,smul_add,smul_add,add_add_add_comm (a • r • x),← add_smul,h₃,one_smul,
    smul_comm a r,smul_comm b r]

theorem bridge_compact (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) :
    IsCompact (bridge A B t) := by
  unfold bridge
  split
  · exact ha.compact.inter_right (erosion_closed ha.compact _ _)
  split
  · next h => exact erosion_compact hb.compact ha.nonempty (inv_pos.mpr (zero_lt_one.trans h))
  exact (hb.compact.smul _).add (ha.compact.smul _)

theorem bridge_convex (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) :
    Convex ℝ (bridge A B t) := by
  unfold bridge
  split
  · exact ha.convex.inter (erosion_convex ha.convex _ _)
  split
  · exact erosion_convex hb.convex _ _
  exact (hb.convex.smul _).add (ha.convex.smul _)

end Planar.NA
