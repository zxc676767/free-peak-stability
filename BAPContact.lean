import BAPCharge
import NICone
import HGBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {s c b y : ℝ} {A K U V W : Set (Space n)}

variable {r : ℝ}

def wall (A : Set (Space n)) (c r : ℝ) (U : Set (Space n)) :=
  2*volume.real ((r • A)∩U)-(1+c)*volume.real (A∩U)

theorem shrink (hw : Convex ℝ W) (hz : 0∈W) (hr : r∈Icc (0:ℝ) 1) :
    r • W ⊆ W := by
  rintro _ ⟨x,hx,rfl⟩
  simpa using hw hx hz hr.1 (sub_nonneg.mpr hr.2) (show r+(1-r)=1 by ring)

/-- Star-shaped competitors may only increase the inner fraction of
volume. This estimate holds before passing to a tangent profile. -/
theorem contract_volume (ha : IsCompact A) (hw : Convex ℝ W) (hz : 0∈W)
    (hr : r∈Icc (0:ℝ) 1) :
    r^n*volume.real (A∩W) ≤ volume.real ((r • A)∩W) := by
  rw [←NI.smul_volume _ hr.1]
  refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left
    (ha.smul r).measure_lt_top.ne)
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  exact ⟨Set.smul_mem_smul_set hx,shrink hw hz hr (Set.smul_mem_smul_set hx')⟩

theorem contract_wall (ha : IsCompact A) (hw : Convex ℝ W) (hz : 0∈W)
    (hr : r∈Icc (0:ℝ) 1) (c : ℝ) :
    (2*r^n-(1+c))*volume.real (A∩W) ≤ wall A c r W := by
  rw [sub_mul,mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (contract_volume ha hw hz hr) (by norm_num)) le_rfl

/-- Inside the window, the reference body agrees with a cone.
Only the trace of the cone on A is needed. -/
def Flat (A K : Set (Space n)) :=
  ∀ x∈A, ∀ r∈Ioc (0:ℝ) 1, r • x∈K ↔ x∈K

theorem flat_plane {l : Space n →L[ℝ] ℝ}
    (h : ∀ x∈A, x∈K ↔ l x≤0) (ha : Convex ℝ A) (hz : 0∈A) : Flat A K := by
  intro x hx r hr
  rw [h _ (shrink ha hz (Ioc_subset_Icc_self hr) (Set.smul_mem_smul_set hx)),
    h x hx,map_smul,smul_eq_mul]
  exact ⟨fun ht => le_of_not_gt fun hp => not_lt_of_ge ht (mul_pos hr.1 hp),
    fun ht => mul_nonpos_of_nonneg_of_nonpos hr.1.le ht⟩

theorem Flat.wall_eq (h : Flat A K) (hr : r∈Ioc (0:ℝ) 1) (c : ℝ) :
    wall A c r K = (2*r^n-(1+c))*volume.real (A∩K) := by
  have he : (r • A)∩K = r • (A∩K) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hk⟩
      exact Set.smul_mem_smul_set ⟨hy,(h y hy r hr).mp hk⟩
    rintro ⟨y,⟨hy,hk⟩,rfl⟩
    exact ⟨Set.smul_mem_smul_set hy,(h y hy r hr).mpr hk⟩
  rw [wall,he,NI.smul_volume _ hr.1.le,sub_mul,mul_assoc]

theorem volume_diff (ha : IsCompact A) (hu : IsCompact U) (hw : IsCompact W)
    (ht : IsCompact V) (hv : V⊆A) :
    volume.real (V∩W)-volume.real (V∩U) ≤ volume.real ((A∩W) \ (A∩U)) := by
  have h₁ := measureReal_inter_add_diff (μ:=volume) (ht.inter hu).measurableSet
    (ht.inter hw).measure_lt_top.ne
  have h₂ := measureReal_mono (show (V∩W)∩(V∩U) ⊆ V∩U from inter_subset_right)
    (μ:=volume) (ht.inter hu).measure_lt_top.ne
  have h₃ := measureReal_mono (show (V∩W) \ (V∩U) ⊆ (A∩W) \ (A∩U) from
    fun _ hx => ⟨⟨hv hx.1.1,hx.1.2⟩,fun hy => hx.2 ⟨hx.1.1,hy.2⟩⟩) (μ:=volume)
    (measure_ne_top_of_subset diff_subset (ha.inter hw).measure_lt_top.ne)
  linarith only [h₁,h₂,h₃]

theorem wall_test (ha : IsCompact A) (hu : IsCompact U) (hw : IsCompact W)
    (hv : Convex ℝ A) (h₀ : 0∈A) (hr : r∈Icc (0:ℝ) 1) (c : ℝ) :
    wall A c r W-wall A c r U ≤ HG.delta (A∩U) (A∩W)+
      c*(volume.real (A∩U)-volume.real (A∩W)) := by
  have h₁ := measureReal_inter_add_diff (μ:=volume) (ha.inter hu).measurableSet
    (ha.inter hw).measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff (μ:=volume) (ha.inter hw).measurableSet
    (ha.inter hu).measure_lt_top.ne
  rw [inter_comm (A∩U) (A∩W)] at h₂
  have h₃ := volume_diff ha hu hw (ha.smul r) (shrink hv h₀ hr)
  unfold wall HG.delta
  linarith only [h₁,h₂,h₃]

theorem wall_lower (ha : IsCompact A) (hu : IsCompact U) (hw : IsCompact W)
    (hv : Convex ℝ A) (h₀ : 0∈A) (hW : Convex ℝ W) (hz : 0∈W)
    (hk : Flat A K) (hb : 0<b) (hy : 0<y) (s c : ℝ) :
    w n s y*((wall A c (clip s b y) K-wall A c (clip s b y) U)) +
       charge n s c b y*(volume.real (A∩W)-volume.real (A∩K)) ≤
      w n s y*(HG.delta (A∩U) (A∩W)+c*(volume.real (A∩U)-volume.real (A∩W))) := by
  have hr := clip_mem (s:=s) hb hy
  have hr' := Ioc_subset_Icc_self hr
  have hm := contract_wall ha hW hz hr' c
  have ht := wall_test ha hu hw hv h₀ hr' c
  rw [hk.wall_eq hr,charge]
  linarith only [mul_le_mul_of_nonneg_left hm (w_pos n s hy).le,
    mul_le_mul_of_nonneg_left ht (w_pos n s hy).le]

end Planar.BAP
