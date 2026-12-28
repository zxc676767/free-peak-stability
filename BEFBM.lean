import BEFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

theorem bm (hn : 0<n) (hx : PR.Solid X) (hy : PR.Solid Y) (ht : 0≤t) :
    volume.real X^(1/(n:ℝ))+t*volume.real Y^(1/(n:ℝ)) ≤
      volume.real (X+t • Y)^(1/(n:ℝ)) := by
  let a := (1+t)⁻¹
  have ha : 0<a := by unfold a; positivity
  have ha' : a+a*t=1 := by
    calc
      _ = a*(1+t) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity : 1+t≠0)
  have hs := hx.compact.add (hy.compact.smul t)
  have hv := hx.convex.add (hy.convex.smul t)
  have hh := ND.bm hn hx.compact hy.compact (hs.smul a)
    hx.convex hy.convex (hv.smul a) hx.pos hy.pos ha.le (mul_nonneg ha.le ht) ha'
    (fun x h y h' => ⟨x+t • y,⟨x,h,_,⟨y,h',rfl⟩,rfl⟩,by dsimp only; rw [smul_add,smul_smul]⟩)
  rw [NI.smul_volume _ ha.le,Real.mul_rpow (pow_pos ha _).le measureReal_nonneg,
    ←Real.rpow_natCast_mul ha.le,mul_one_div_cancel (show (n:ℝ)≠0 by positivity),
    Real.rpow_one,mul_assoc,←mul_add] at hh
  exact le_of_mul_le_mul_left hh ha

end Planar.BEF
