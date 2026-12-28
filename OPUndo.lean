import ORResult
import OPMove
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


open LK LT LU JGTV ND Ref
variable {m : ℕ} {s a E : ℝ} {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o : Space n}


theorem segment_move (A B : Set (Space n)) (z w : Space n) (t : ℝ) :
    ON.segment (move B (-w) z) (move A w z) t =
      NJ.center (mix A B t) (t • (z+w)+(1-t) • (z+-w)) := by
  rw [move,move,center_twice,center_twice,ON.segment,add_comm]
  ext x
  change x∈_ ↔ _+x∈mix A B t
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    rw [add_add_add_comm,←smul_add,←smul_add]
    exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)
  rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩
  refine ⟨_,⟨a-(z+w),?_,rfl⟩,_,⟨b-(z+-w),?_,rfl⟩,?_⟩
  · change z+w+(a-(z+w))∈A;simpa using ha
  · change z+-w+(b-(z+-w))∈B;simpa using hb
  dsimp only at he ⊢
  rw [smul_sub,smul_sub,sub_add_sub_comm,he]
  abel

theorem actual_volume (he : MeasurePreserving e volume volume)
    (f : Space n → ℝ) (u v : ℝ) (o w z : Space n) (t : ℝ) :
    volume.real (ON.segment (move (normalized f v e o) (-w) z)
      (move (normalized f u e o) w z) t) =
      volume.real (mix (unitLevel f u) (unitLevel f v) t) := by
  rw [segment_move,center_vol,normalized,normalized,mix_aff,volume_aff he]

theorem secant_volume {u v : ℝ} (hn : 0<n) (h : Roots n s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (o w z : Space n) (t : ℝ) :
    volume.real (ON.segment (move (normalized f v e o) (-w) z)
      (move (normalized f u e o) w z) t) =
      volume.real (mix (JGTV.H s u v f 0 u) (JGTV.H s u v f 0 v) t) := by
  obtain ⟨hu,hv⟩ := H_unit hf hn h.lo h.hi hk 0
  rw [actual_volume he,body_eq hn hf h.lo hk hc hu,body_eq hn hf (h.lo.trans h.hi) hk hc hv]

end Planar.OP
