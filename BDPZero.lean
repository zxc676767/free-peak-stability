import BCWDistance
import BCVResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDP
open Dimension NP BCW BCQ
variable {j : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (j+2)} {h m : ι → ℝ}
    {X Y : Set (Space (j+2))} {u : Space (j+2)} {s z : ℝ}

/-- A single global square-root bound already forces the optimal marked
price to vanish whenever the recovery path has zero quadratic energy. -/
theorem zero (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : OQ.Q X X Y=0) :
    value (BCL.bill s l h (fun i => supVal Y (l i)) m)=0 := by
  obtain ⟨f,hf,ht⟩ := BAV.marked_laws hs hk hp hz
  obtain ⟨L,_,hL⟩ := LU.global_dist (by omega) hs
  obtain ⟨b,x,hx⟩ := (BCQ.marked (by omega) hs (weights hF) l h
    (fun i => supVal Y (l i))).1.1
  have hc : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  apply le_antisymm _ ((BCL.nonneg (by omega) hs hc (weights hF) _ b x).trans (hx _ hc))
  by_contra! hv
  obtain ⟨c,hc₀,hc'⟩ := exists_between (div_pos hv (mul_pos (by norm_num : (0:ℝ)<2) hk.pos))
  have hl := BCW.distance (by omega) hs hk hz hp hF hf c hc'
  have hr := ht.sqrt.const_mul L
  rw [he,Real.sqrt_zero,mul_zero] at hr
  obtain ⟨d,hd,ha,hb⟩ := (eventually_mem_nhdsWithin.and
    (hl.and (hr.eventually_lt_const hc₀))).exists
  change 0<d at hd
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hd.le,←mul_div_assoc,div_lt_iff₀ hd] at hb
  exact not_le.mpr hb (ha.trans (hL _ (hf d hd).1))

theorem zero_fit (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : OQ.Q X X Y=0) :
    ∃ b x, ∀ i, 0<m i → supVal Y (l i)-l i x-b*h i=0 :=
  (BCV.zero (by omega) hs (weights hF) l h (fun i => supVal Y (l i))).mp
    (zero hs hk hz hp hF he)

end Planar.BDP
