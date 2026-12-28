import BCWTransfer
import BBWProbe
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open BCH

theorem closed_fan (w : Patch K l) : IsCompact (fan w.region) :=
  fan_compact (properties w).1 (properties w).2.1 ⟨_,(properties w).2.2⟩

set_option maxHeartbeats 600000 in
theorem projected (w : Patch K l) (hz : l w.q=0) (hn : 1<n+1)
    (hk : PR.Solid K) (h₀ : 0∈K) (hp : PR.Solid P)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 β))
    (hZ : Tendsto Z atTop (𝓝 x)) (hu : 0<u) (ht : t∈Ioc (0:ℝ) 1) :
    Tendsto (fun j => probe (fan w.region) K (pull K P u (D j) (u+D j*b j) (Z j)) (D j) t)
      atTop (𝓝 (volume.real (shadow w)/w.z*(supVal P l-l x-β*supVal K l)*u⁻¹*t^n)) := by
  obtain ⟨p,hp₀,he,hh⟩ := sup_bound hp l
  have he' : ∀ y∈P, (w.e y).1 ≤ (w.e p).1 := by
    intro y hy
    rw [w.he,w.he]
    exact hh y hy
  have hr := BBW.scale hD hb u
  obtain ⟨C,hC,h⟩ := near w hz hk.convex h₀ hd hr hu hZ hp₀ he'
  have hh' := shrink (fan_convex w.region) (tip _) (Ioc_subset_Icc_self ht)
  have heq : (t • fan w.region)∩K=below w.e (t • fan w.region) 0 := by
    ext v
    exact and_congr_right fun hv => at_fan w hz hk.convex h₀ v (hh' hv)
  have hl := ((l.continuous.tendsto x).comp hZ).const_sub (l p)
  have hlim := hl.div hr hu.ne'
  rw [←w.support hk,hz,mul_zero,sub_zero,he,
    show volume.real (shadow w)/w.z*(l p-l x)*u⁻¹*t^n =
      (volume.real (shadow w)/w.z*t^n)*((l p-l x)/u) by rw [div_eq_mul_inv (l p-l x)];ring]
  refine transfer (e:=w.e) (U:=fun j => pull K P u (D j) (u+D j*b j) (Z j))
    hn hd hD hC ((closed_fan w).smul _) (closed_fan w) heq ?_
    (patch_scaled w hz ht.1) hlim
  filter_upwards [h] with j hj
  intro v hv hnot
  simpa only [w.he,mul_div_assoc,Function.comp_apply] using hj v (hh' hv) hnot

end Planar.BCW
