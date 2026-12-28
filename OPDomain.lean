import OPShiftPlan
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


def shell (K : Set (Space n)) := K ∩ {x | 1/2 ≤ gauge K x}

theorem shell_compact (hk : PR.Solid K) (h₀ : 0∈interior K) : IsCompact (shell K) :=
  hk.compact.inter_right (isClosed_le continuous_const
    (continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp h₀)))

theorem shell_lower (hk : PR.Solid K) (h₀ : 0∈interior K) :
    ∃ a>0, ∀ x∈shell K, a ≤ ‖x‖ := by
  have ht := (continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp h₀)).continuousAt
    (x:=0)
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp
    (ht.preimage_mem_nhds (gt_mem_nhds (show gauge K 0 < 1/2 by simp)))
  refine ⟨a,ha,fun x hx => le_of_not_gt ?_⟩
  intro h
  exact not_lt.mpr (show 1/2 ≤ gauge K x from hx.2) (hh (show x∈ball 0 a by rwa [mem_ball,dist_zero_right]))

theorem face_max (hk : PR.Solid K) (hx : Touch K x p) (hy : y∈face K p) :
    p y = 1 ∧ ∀ q : Dual n, supVal K q=1 → q y ≤ 1 :=
  ⟨(show p y=supVal K p from hy.2).trans hx.support,
    fun q hq => (sup_mem hk hy.1 q).trans_eq hq⟩

theorem touch_mono (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hx : Touch K x p) (hy : Touch K y q) :
    0≤(p-q) (x-y) := by
  simp only [ContinuousLinearMap.sub_apply,map_sub]
  linarith only [hx.eq,hy.eq,hx.max hk h₀ hy.nz,hy.max hk h₀ hx.nz]

theorem shell_line (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hx : x∈shell K) (hp : Touch K x p) (hy : y∈face K p)
    (ht : 0≤t) (ht' : t≤1) : line x y t ∈ shell K := by
  have he : line x y t=(1-t) • x + t • y := by rw [line,sub_smul,one_smul,smul_sub];abel
  rw [he]
  refine ⟨hk.convex hx.1 hy.1 (sub_nonneg.mpr ht') ht (by ring),?_⟩
  have hh : 1/2 ≤ p ((1-t) • x + t • y) := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hp.eq,(face_max hk hp hy).1]
    linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht'),ht]
  have hn : (1-t) • x + t • y ≠ 0 := by
    intro hn
    rw [hn,map_zero] at hh
    norm_num at hh
  exact hh.trans (hp.max hk h₀ hn)

theorem back_contact (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : Touch K x p) (hy : y∈face K p)
    (ht : 0≤t) (ht' : t<1) (hq : Touch K (line x y t) q) :
    Touch K x q := by
  have hh := (hp.max hk h₀ hq.nz).trans_eq hq.eq.symm
  have he : line x y t=(1-t) • x + t • y := by rw [line,sub_smul,one_smul,smul_sub];abel
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,(face_max hk hp hy).1,hp.eq] at hh
  refine ⟨hp.nz,hq.support,le_antisymm (hq.max hk h₀ hp.nz) ?_⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
  linarith only [hh,mul_le_mul_of_nonneg_left ((face_max hk hp hy).2 q hq.support) ht]

end Planar.OP
