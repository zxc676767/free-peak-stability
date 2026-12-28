import BBCTrace
import OUVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

def poly (K X : Set (Space (m+2))) := path K (K+X)
def lin (K X : Set (Space (m+2))) := (poly K X).derivative.eval 0
def quad (K X : Set (Space (m+2))) := (poly K X).derivative.derivative.eval 0
def mixed (K X Y : Set (Space (m+2))) := (quad K (X+Y)-quad K X-quad K Y)/2

theorem formula (hk : PR.Solid K) (hx : PR.Solid X) :
    (∀ t∈Icc (0:ℝ) 1, (poly K X).eval t=(1+t)^ (m+2)*(path K X).eval (t/(1+t))) ∧
    (∀ t∈Icc (0:ℝ) 1, 0<1+t) := by
  simpa only [one_mul] using OU.homothetic_path (s:=1) (r:=1) hk hx
    (sum_solid hk hx) (by norm_num) zero_le_one (fun p => by rw [sum_read hk hx];ring)

theorem eval (hk : PR.Solid K) (hx : PR.Solid X) (ht : t∈Ioo (0:ℝ) 1) :
    (poly K X).eval t=volume.real (K+t • X) :=
  ((formula hk hx).1 t (Ioo_subset_Icc_self ht)).trans (OU.positive_volume hk hx ht.1)

theorem zero (hk : PR.Solid K) (hx : PR.Solid X) : (poly K X).eval 0=volume.real K :=
  OQ.start hk (sum_solid hk hx)

theorem coeff (hk : PR.Solid K) (hx : PR.Solid X) :
    lin K X = ((m+2:ℕ):ℝ)*volume.real K+(path K X).derivative.eval 0 ∧
    quad K X = ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*volume.real K+
      2*((m+1:ℕ):ℝ)*(path K X).derivative.eval 0+(path K X).derivative.derivative.eval 0 := by
  have hp := OU.homothetic_path (s:=1) (r:=1) hk hx (sum_solid hk hx)
    (by norm_num) zero_le_one (fun p => by rw [sum_read hk hx];ring)
  simpa only [lin,quad,poly,mul_one,one_mul,one_pow,OQ.start hk hx] using OU.reparam hp.1 hp.2

theorem first (hk : PR.Solid K) (hx : PR.Solid X) :
    Tendsto (fun t => (volume.real (K+t • X)-volume.real K)/t) (𝓝[>] (0:ℝ)) (𝓝 (lin K X)) := by
  have hd := ((poly K X).hasDerivAt 0).tendsto_slope_zero.mono_left
    (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun t h => (show 0<t from h).ne'))
  refine hd.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht hu
  rw [zero_add,eval hk hx ⟨ht,hu⟩,zero hk hx,smul_eq_mul,inv_mul_eq_div]

end Planar.BEM
