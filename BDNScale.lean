import ORCovariant
import ORExcess
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}
open OR
variable {m k : ℕ} {X Y : Set (Space (m+2))} {r d t : ℝ}
  {f : Dir (m+2) → ℝ} {E : ℝ} {δ : ℕ → ℝ} {R : ℕ → OR.Trial m}

theorem scale_segment (ha : PR.Solid A) (hb : PR.Solid B)
    (hr : 0<r) (ht : t∈Icc (0:ℝ) 1) :
    ON.segment (r • A) (r • B) t = r • ON.segment A B t := by
  apply eq_support (stable (solid_scaled ha hr) (solid_scaled hb hr) ht)
    (solid_scaled (stable ha hb ht) hr)
  intro q
  rw [support (solid_scaled ha hr) (solid_scaled hb hr) ht,
    sup_scaled (stable ha hb ht) hr,support ha hb ht,sup_scaled ha hr,sup_scaled hb hr]
  ring

theorem scale_path (ha : PR.Solid A) (hb : PR.Solid B) (hr : 0<r) :
    path (r • A) (r • B)=Polynomial.C (r^n)*path A B := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Icc_infinite zero_lt_one).mono fun t ht => ?_
  rw [mem_setOf_eq,OQ.value (solid_scaled ha hr) (solid_scaled hb hr) ht,scale_segment ha hb hr ht,
    NI.smul_volume _ hr.le,Polynomial.eval_mul,Polynomial.eval_C,OQ.value ha hb ht]

theorem scale_energy (ha : PR.Solid X) (hb : PR.Solid Y) (hr : 0<r) (d t : ℝ) :
    OQ.energy (r • X) (r • Y) d t=OQ.energy X Y d t := by
  have aux (u v w : ℝ) : r^(m+2)*u/(v*(r^(m+2)*w))=u/(v*w) := by
    rw [mul_left_comm v,mul_div_mul_left _ _ (pow_pos hr _).ne']
  simp only [OQ.energy,scale_path ha hb hr,ON.curvature,ON.logSlope,Polynomial.derivative_mul,
    Polynomial.derivative_C,zero_mul,zero_add,Polynomial.eval_mul,Polynomial.eval_C,aux]

/-- A simultaneous rescaling of the base and its virtual velocity preserves
the exact normalized quadratic energy on the segment. -/
theorem scale_Q (ha : PR.Solid X) (hb : PR.Solid Y) (hr : 0<r) (hd : 0<d)
    (ht : t∈Ioo (0:ℝ) 1) :
    OQ.Q (r • ON.segment X Y t) ((r/d) • X) ((r/d) • Y)=OQ.energy X Y d t := by
  have h : Diff (r • X) (r • Y) ((r/d) • X) ((r/d) • Y) d := by
    intro q
    rw [sup_scaled ha hr,sup_scaled hb hr,sup_scaled ha (div_pos hr hd),
      sup_scaled hb (div_pos hr hd)]
    field_simp
  rw [← scale_segment ha hb hr (Ioo_subset_Icc_self ht),
    OQ.identify (solid_scaled ha hr) (solid_scaled hb hr)
      (solid_scaled ha (div_pos hr hd)) (solid_scaled hb (div_pos hr hd)) h hd ht,
    scale_energy ha hb hr]

theorem scale_error (hk : PR.Solid K) (hi : 0∈interior K)
    (ha : PR.Solid A) (hb : PR.Solid B) (hr : 0<r) (hd : 0<d) (k : ℕ) (F : Dir n → ℝ) :
    OQ.error k (r • K) ((r/d) • A) ((r/d) • B) 0 1 F =
      OQ.error k K A B 0 d F := by
  apply integral_congr_ae
  filter_upwards [OR.scale_nu hk hi hr] with ω hω
  simp only [OQ.loss,hω,sup_scaled ha (div_pos hr hd),sup_scaled hb (div_pos hr hd),
    OR.sup_dual ha (inv_pos.mpr hr),OR.sup_dual hb (inv_pos.mpr hr),div_one]
  rw [show r/d*(r⁻¹*supVal B (nu K 0 ω))-r/d*(r⁻¹*supVal A (nu K 0 ω)) =
      (supVal B (nu K 0 ω)-supVal A (nu K 0 ω))/d by field_simp;ring]

end Planar.BDN
