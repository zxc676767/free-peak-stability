import BENMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}
open BEM
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : ι → Dual (m+2)}
    {v : κ → Dual (m+2)} {b : ι → ℝ} {c : κ → ℝ}
variable {μ α w : ι → ℝ} {a' b' d : κ → ℝ} {M τ : ℝ}

theorem expand (hv : volume.real K=1) (H : Atoms K X v a' b' d)
    (hy : PR.Solid Y) (hz : PR.Solid Z) (ht : 0<τ) :
    let N := ((m+2:ℕ):ℝ)
    let R := ((m+1:ℕ):ℝ)
    (∑ i,(supVal Z (v i)-supVal Y (v i))*(lin K X/N*a' i-d i/R))/(1/R*τ)=
      N*R*(cross K X Z-cross K X Y)/τ := by
  intro N R
  have hN : 0<N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  have h (i : κ) : (supVal Z (v i)-supVal Y (v i))*(lin K X/N*a' i-d i/R)=
      lin K X/N*(a' i*supVal Z (v i)-a' i*supVal Y (v i))-
      (d i*supVal Z (v i)-d i*supVal Y (v i))/R := by ring
  simp_rw [h,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,Finset.sum_sub_distrib,
    ←H.left Z hz,←H.left Y hy,←H.derivative Z hz,←H.derivative Y hy]
  rw [cross,cross,hv]
  change _=N*R*((lin K X*lin K Z/(N*1)^2-BEM.mixed K X Z/(N*R*1))-
    (lin K X*lin K Y/(N*1)^2-BEM.mixed K X Y/(N*R*1)))/τ
  field_simp
  ring

end Planar.BEN
