import IDBStar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ}

theorem scale_fee (n : ℕ) (s r h : ℝ) (ht : 0≤t) :
    fee n s (r*t) (h*t) = t * fee n s r h := by
  unfold fee
  rw [←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [show ((T s y)⁻¹-q n s)*(r*t)-h*t = t*(((T s y)⁻¹-q n s)*r-h) by ring,
    abs_mul,abs_of_nonneg ht]
  ring

theorem cost_int (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hr : Integrable R μ) (hb : Integrable B μ) (hv : Integrable V μ) :
    Integrable (fun ω => cost n s 0 (R ω) (B ω) (V ω)) μ := by
  have ht : IntegrableOn (fun x => slope n x*den n x) (Ioc (0:ℝ) 1) :=
    (show Continuous (fun x => slope n x*den n x) by unfold slope den; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := fee_int (by omega : 0<n) hs (hr.mul_prod (den_int n))
    (((hb.sub (hr.const_mul (q n s))).mul_prod (den_int n)).add (hv.mul_prod ht))
  refine hh.integral_prod_left.congr ?_
  filter_upwards with ω
  rw [uncharge hn hs,zero_mul,add_zero]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change fee n s (R ω*den n x) ((B ω-q n s*R ω)*den n x+V ω*(slope n x*den n x))=_
  rw [show (B ω-q n s*R ω)*den n x+V ω*(slope n x*den n x)=
    (B ω+slope n x*V ω-q n s*R ω)*den n x by ring,scale_fee _ _ _ _ (strict_den hn hx.1).le]

end Planar.IDB