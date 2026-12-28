import VFree
import MTBase
import BLGauges
import JZLaw

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

def X : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
def point (u : ℝ) : Space 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => u)
@[simp] theorem X_point (u : ℝ) : X (point u) = u := rfl
@[simp] theorem point_X (x : Space 1) : point (X x) = x := by
  ext i
  have he : i = 0 := Subsingleton.elim _ _
  rw [he]
  rfl

theorem X_mp : MeasurePreserving X volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 1))

def box (a b : ℝ) := X ⁻¹' Icc a b

theorem mem_box : x ∈ box a b ↔ a ≤ X x ∧ X x ≤ b := Iff.rfl

theorem box_vol (hab : a ≤ b) : volume.real (box a b) = b-a :=
  (X_mp.measureReal_preimage measurableSet_Icc.nullMeasurableSet).trans
    (Real.volume_real_Icc_of_le hab)

theorem box_compact (a b : ℝ) : IsCompact (box a b) := by
  have he : box a b = point '' Icc a b := by
    ext x
    exact ⟨fun hx => ⟨X x,hx,point_X x⟩,by
      rintro ⟨u,hu,rfl⟩
      exact show a ≤ u ∧ u ≤ b from hu⟩
  have hc : Continuous point :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i => continuous_id)
  rw [he]
  exact isCompact_Icc.image hc

theorem box_solid (hab : a < b) : PR.Solid (box a b) := by
  refine ⟨box_compact a b,?_,by rw [box_vol hab.le];exact sub_pos.mpr hab⟩
  intro x hx y hy u v hu hv huv
  exact (show X (u • x + v • y) ∈ Icc a b by
    rw [map_add,map_smul,map_smul]
    exact convex_Icc a b (show X x ∈ Icc a b from hx) hy hu hv huv)

theorem box_shell (ht : 0 < t) :
    shell (box a b) z t = box (X z + a*t) (X z + b*t) := by
  ext x
  rw [shell_iff ht,mem_box,mem_box,map_smul,map_sub,smul_eq_mul,
    ← div_eq_inv_mul,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

def band (z : Space 1) (m a b : ℝ) := box (X z-a/m) (X z+b/m)

theorem band_inter (z : Space 1) (hm : 0 < m) (a b u v : ℝ) :
    band z m a b ∩ band z m u v = band z m (min a u) (min b v) := by
  ext x
  simp only [band,mem_inter_iff,mem_box,sub_le_comm (a:=X z) (c:=X x),
    ← sub_le_iff_le_add',le_div_iff₀ hm,le_min_iff]
  tauto

theorem band_ord (z : Space 1) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    X z-a/m ≤ X z+b/m :=
  (sub_le_self _ (div_nonneg ha hm.le)).trans (le_add_of_nonneg_right (div_nonneg hb hm.le))

theorem band_vol (z : Space 1) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    m * volume.real (band z m a b) = a+b := by
  rw [band,box_vol (band_ord z hm ha hb)]
  field_simp
  ring

end Planar.FO
