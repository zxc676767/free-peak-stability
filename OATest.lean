import OAWeights
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

def anchor (A : Set E) : E := (right A,roof A KL.up 0)
def spanSize (A : Set E) := right A-left A+roof A KL.up 0+roof A KL.down 0
def readout (A : Set E) (p : E) :=
  topVal A p - (p.1*(anchor A).1+p.2*(anchor A).2)

theorem atom (h : KL.Body A) (ha : a≤1) (hb : b≤1) :
    (test a b ha hb).obs A true=topVal A (a,b) := by
  simp only [Data.obs,test,ray,Chain.density,if_true]
  rcases lt_trichotomy b 0 with hl|rfl|hl
  · simp [hl.ne,abs_of_neg hl,max_eq_right hl.le,max_eq_left (neg_nonneg.mpr hl.le)]
    rw [← mul_neg]
    apply top_mul h _ (neg_pos.mpr hl)
    intro x
    change (-x.2 - a / b*x.1)* -b = a*x.1+b*x.2
    field_simp [hl.ne]
    ring
  · simpa using horiz h a
  simp [hl.ne',abs_of_pos hl,max_eq_left hl.le,max_eq_right (neg_nonpos.mpr hl.le)]
  apply top_mul h _ hl
  intro x
  change (x.2 - -a / b*x.1)*b = a*x.1+b*x.2
  field_simp
  ring

open KL.Plane

def Reads (e : E ≃L[ℝ] Space 2) (P : Set (Space 2)) (p : E) :=
  LH.Body P ∧ ∀ D, LH.Body D →
    2*mixed D P = readout (e ⁻¹' D) p + spanSize (e ⁻¹' D)

theorem exists_test {e : E ≃L[ℝ] Space 2} (he : MeasurePreserving e volume volume)
    (p : E) (ha : p.1≤1) (hb : p.2≤1) : ∃ P, Reads e P p := by
  have hw : Weight μ (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall (fun _ => ⟨zero_le_one, le_rfl⟩)⟩
  obtain ⟨P,hP,ht⟩ := (test p.1 p.2 ha hb).realize_test he hw (balance ha hb)
  refine ⟨P,hP,fun D hD => ?_⟩
  rw [ht D hD,integral_count,Fintype.sum_bool,atom (hD.pre e)]
  simp [Data.obs,test,ray,Chain.density,readout,anchor,spanSize]
  ring

end Planar.OA
