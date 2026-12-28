import BCUPrism

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCU
open Dimension NP BAP BCF BCW
variable {n : ℕ} {F K : Set (Space (n+1))}
  {e e' : NI.Chart n} {p : Space (n+1)} {b z z' : ℝ} {l : Dual (n+1)}

theorem compact_mass (he : ∀ x, (e x).1=l x) (hj : Jacobian e z) (hz : 0<z)
    (hf : ∀ x∈F, l x=b) (hp : l p=1) (hc : IsCompact F) :
    volume (tangential e F)=ENNReal.ofReal z * volume (prism F p) := by
  have h := congrArg ENNReal.ofReal (hj _ (compact_prism hc p))
  rw [ofReal_measureReal ((compact_prism hc p).image e.continuous).measure_lt_top.ne,
    ENNReal.ofReal_mul hz.le,ofReal_measureReal (compact_prism hc p).measure_lt_top.ne,
    prism_volume he hf hp hc] at h
  exact h

/-- The ratio equals the ambient volume of an extrusion, even for a
closed unbounded face. Exhaustion is carried out before taking real parts. -/
theorem ratio (he : ∀ x, (e x).1=l x) (hj : Jacobian e z) (hz : 0<z)
    (hf : ∀ x∈F, l x=b) (hp : l p=1) (hc : IsClosed F) :
    volume.real (tangential e F)/z=volume.real (prism F p) := by
  let A := fun j : ℕ => F∩closedBall 0 (j:ℝ)
  have hA (j) : IsCompact (A j) := (isCompact_closedBall _ _).inter_left hc
  have hmono : Monotone A := fun i j hij =>
    inter_subset_inter_right _ (closedBall_subset_closedBall (show (i:ℝ)≤(j:ℝ) by exact_mod_cast hij))
  have hU : F = ⋃ j, A j := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_gt (dist x 0)
      exact mem_iUnion.mpr ⟨j,hx,mem_closedBall.mpr hj.le⟩
    intro hx
    obtain ⟨_,hx'⟩ := mem_iUnion.mp hx
    exact hx'.1
  have ht : Monotone (fun j => tangential e (A j)) :=
    fun _ _ hij => image_mono (hmono hij)
  have hp' : Monotone (fun j => prism (A j) p) := fun _ _ hij =>
    image_mono (Set.prod_mono (hmono hij) (Subset.refl _))
  have hu : volume (tangential e F) = ENNReal.ofReal z*volume (prism F p) := by
    rw [hU,tangential,image_iUnion,prism,iUnion_prod_const,image_iUnion]
    change volume (⋃ j, tangential e (A j)) = ENNReal.ofReal z * volume (⋃ j, prism (A j) p)
    rw [ht.measure_iUnion,hp'.measure_iUnion,ENNReal.mul_iSup]
    exact iSup_congr fun j => compact_mass he hj hz (fun x hx => hf x hx.1) hp (hA j)
  rw [Measure.real,hu,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.le,
    mul_div_cancel_left₀ _ hz.ne']
  rfl

end Planar.BCU



