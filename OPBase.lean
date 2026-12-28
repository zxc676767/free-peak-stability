import NPResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}


/-- Radial lengths per unit of the parameter vector x. -/
def reach (C : Set (Space n)) (x : Space n) := (gauge C x)⁻¹

/-- The chord loss is expressed per unit of midpoint radius. -/
def loss (A B C : Set (Space n)) (x : Space n) :=
  2 - (reach A x + reach B x) * gauge C x

def osc (p q : Dual n) (x y : Space n) := (q-p) (y-x)

structure Pair (A B C : Set (Space n)) : Prop where
  a : PR.Solid A
  b : PR.Solid B
  c : PR.Solid C
  a0 : 0∈interior A
  b0 : 0∈interior B
  c0 : 0∈interior C
  mid : C = JS.mix A B (1/2)

structure Touch (C : Set (Space n)) (x : Space n) (p : Dual n) : Prop where
  nz : x≠0
  support : supVal C p = 1
  eq : p x = gauge C x

theorem gauge_good (hc : PR.Solid C) (hz : 0∈interior C) (hx : x≠0) :
    0 < gauge C x :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hz))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hc.compact.isBounded)).mpr hx

theorem ray (hc : PR.Solid C) (hz : 0∈interior C) (hx : x≠0) :
    0 < reach C x ∧ reach C x • x ∈ C := by
  have hg := gauge_good hc hz hx
  have hr : 0 < reach C x := inv_pos.mpr hg
  refine ⟨hr,?_⟩
  have hf : reach C x • x ∈ frontier C := by
    rw [← gauge_eq_one_iff_mem_frontier hc.convex (mem_interior_iff_mem_nhds.mp hz),
      gauge_smul_of_nonneg hr.le,smul_eq_mul,reach,inv_mul_cancel₀ hg.ne']
  exact hc.compact.isClosed.closure_subset hf.1

theorem ray_le (ha : PR.Solid A) (hz : 0∈interior A) (hy : y≠0) (p : Dual n) :
    reach A y * p y ≤ supVal A p := by
  have h := sup_mem ha (ray ha hz hy).2 p
  rwa [map_smul,smul_eq_mul] at h

theorem Touch.max (hp : Touch C x p) (hc : PR.Solid C) (hz : 0∈interior C)
    (hy : y≠0) : p y ≤ gauge C y := by
  have hh := ray_le hc hz hy p
  rw [hp.support,reach,inv_mul_le_iff₀ (gauge_good hc hz hy),mul_one] at hh
  exact hh

theorem osc_pos (h : Pair A B C) (hp : Touch C x p) (hq : Touch C y q) :
    0 ≤ osc p q x y := by
  simp only [osc,ContinuousLinearMap.sub_apply,map_sub]
  linarith only [hp.eq,hq.eq,hp.max h.c h.c0 hq.nz,hq.max h.c h.c0 hp.nz]

theorem loss_pos (h : Pair A B C) (hq : Touch C y q) : 0 ≤ loss A B C y := by
  have he := sup_midpoint h.a h.b h.c h.mid q
  rw [hq.support] at he
  rw [loss,← hq.eq,add_mul]
  linarith only [he,ray_le h.a h.a0 hq.nz q,ray_le h.b h.b0 hq.nz q]

theorem step (h : Pair A B C) (hp : Touch C x p) (hq : Touch C y q)
    (ha : reach A y ≤ L) (hb : reach B y ≤ L) :
    |supVal A q - supVal A p| ≤ loss A B C y + L * osc p q x y := by
  have hu := sup_midpoint h.a h.b h.c h.mid p
  have hv := sup_midpoint h.a h.b h.c h.mid q
  rw [hp.support] at hu
  rw [hq.support] at hv
  have hn : 0 ≤ q y - p y := sub_nonneg.mpr ((hp.max h.c h.c0 hq.nz).trans_eq hq.eq.symm)
  have hv' : q y-p y ≤ osc p q x y := by
    simp only [osc,ContinuousLinearMap.sub_apply,map_sub]
    linarith only [hp.eq,hq.max h.c h.c0 hp.nz]
  have hl := (ray h.a h.a0 hq.nz).1.le.trans ha
  have hh₁ := mul_le_mul ha hv' hn hl
  have hh₂ := mul_le_mul hb hv' hn hl
  rw [loss,← hq.eq,abs_le,add_mul]
  constructor
  · linarith only [hu,hv,hh₂,ray_le h.b h.b0 hq.nz p,ray_le h.a h.a0 hq.nz q]
  linarith only [hv,hh₁,ray_le h.a h.a0 hq.nz p,ray_le h.b h.b0 hq.nz q]

end Planar.OP
