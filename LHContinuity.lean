import LHHausdorff

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

open Metric
variable {ι : Type*} {L : Filter ι} {D G : ι → Set (Space 2)}

theorem mixed_fixed (hA : Body A) (hB : Body B) (hD : ∀ᶠ i in L, Body (D i))
    (hc : Tendsto (fun i => hausdorffDist A (D i)) L (𝓝 0)) :
    Tendsto (fun i => mixed B (D i)) L (𝓝 (mixed B A)) := by
  have hh := hc.mul_const (mixed disk B)
  rw [zero_mul] at hh
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hD,hh.eventually_lt_const hε] with i hi he
  rw [dist_comm,Real.dist_eq,symm B A,symm B (D i)]
  exact (mixed_lipschitz hA hi hB).trans_lt he

theorem mixed_limit (hA : Body A) (hB : Body B)
    (hD : ∀ᶠ i in L, Body (D i)) (hG : ∀ᶠ i in L, Body (G i))
    (ha : Tendsto (fun i => hausdorffDist A (D i)) L (𝓝 0))
    (hb : Tendsto (fun i => hausdorffDist B (G i)) L (𝓝 0)) :
    Tendsto (fun i => mixed (D i) (G i)) L (𝓝 (mixed A B)) := by
  have hu := ha.mul (mixed_fixed hB disk_body hG hb)
  rw [zero_mul] at hu
  have hv := mixed_fixed hB hA hG hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hD,hG,hu.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with i hd hg he he'
  have hh := (mixed_lipschitz hA hd hg).trans_lt he
  rw [← Real.dist_eq,dist_comm] at hh
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hh he').trans_eq (add_halves _))

theorem volume_limit (hA : Body A) (hD : ∀ᶠ i in L, Body (D i))
    (ha : Tendsto (fun i => hausdorffDist A (D i)) L (𝓝 0)) :
    Tendsto (fun i => volume.real (D i)) L (𝓝 (volume.real A)) := by
  have h := mixed_limit hA hA hD hD ha ha
  rw [diagonal hA] at h
  exact h.congr' (hD.mono (fun _ hd => diagonal hd))

end Planar.LH
