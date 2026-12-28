import BCHBounds
import BCHCore
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


/-- Quantitative, two-sided squeeze of the difference quotient. -/
theorem squeeze (he : Jacobian e z) (hz : 0<z) (hA : IsCompact A) (hv : Convex ℝ A)
    (hG : IsCompact G) (hu : ∀ x∈A, (e x).2∈G) (hl : ∀ u∈G, e.symm (0,u)∈A)
    (ha : 0<a) (hp : ∃ p, ∀ v∈Icc (-a) a, e.symm (v,p)∈A)
    (hb : b≠0) (hba : |b|/a≤1) :
    (mass e A b-mass e A 0)/b∈Icc
      ((1-|b|/a)^n*volume.real G/z) (volume.real G/z) := by
  obtain ⟨p,hp⟩ := hp
  have ht : |b|/a∈Ioc (0:ℝ) 1 := ⟨div_pos (abs_pos.mpr hb) ha,hba⟩
  have hi : b∈Icc (-(|b|/a*a)) (|b|/a*a) := by
    rw [div_mul_cancel₀ _ ha.ne']
    exact abs_le.mp le_rfl
  rw [←core_volume G p hba]
  exact quotient he hz hA hG hu (thick hv hl hp ht) hi hb

/-- An exact derivative at the central section, including when the
section has zero volume. Only one transverse segment is needed. -/
theorem derivative (he : Jacobian e z) (hz : 0<z) (hA : IsCompact A) (hv : Convex ℝ A)
    (hG : IsCompact G) (hu : ∀ x∈A, (e x).2∈G) (hl : ∀ u∈G, e.symm (0,u)∈A)
    (ha : 0<a) (hp : ∃ p, ∀ v∈Icc (-a) a, e.symm (v,p)∈A) :
    HasDerivAt (fun b : ℝ => volume.real (A ∩ {x | (e x).1≤b})) (volume.real G/z) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,smul_eq_mul,inv_mul_eq_div]
  have hi : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun b : ℝ => |b|/a) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero,zero_div] using hi.abs.div_const a
  have hf : Tendsto (fun b : ℝ => (1-|b|/a)^n*volume.real G/z)
      (𝓝[≠] 0) (𝓝 (volume.real G/z)) := by
    simpa only [sub_zero,one_pow,one_mul] using
      (((ht.const_sub 1).pow n).mul_const (volume.real G)).div_const z
  have hh : ∀ᶠ b in 𝓝[≠] (0:ℝ),
      (mass e A b-mass e A 0)/b∈Icc ((1-|b|/a)^n*volume.real G/z) (volume.real G/z) := by
    filter_upwards [eventually_mem_nhdsWithin,ht.eventually_lt_const zero_lt_one] with b hb hb'
    exact squeeze he hz hA hv hG hu hl ha hp hb hb'.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf tendsto_const_nhds
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end Planar.BCH
