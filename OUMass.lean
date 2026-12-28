import OUCoefficient
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

open BP
/-- Finiteness and positivity for every scale, obtained by integrating
the exact polynomial in the Minkowski parameter. -/
theorem layer_mass_pos (hk : PR.Solid K) (hd : PR.Solid D)
    (hs : 0<1+(n:ℝ)*s) (hτ : 0<τ) :
    0<∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • K+τ • D) := by
  obtain ⟨P,hP,_,he⟩ := positive_polynomial hk hd
  let F := fun y => Real.exp (-y)*volume.real (T s y • K+τ • D)
  let G := fun i : ℕ => fun y : ℝ => P.coeff i*τ^i*(Real.exp (-y)*(T s y)^(n-i))
  have hp (y : ℝ) (_ : y∈Ioi (0:ℝ)) : 0<F y :=
    mul_pos (Real.exp_pos _) (solid_mix hk hd _ hτ).pos
  have hi (i : ℕ) (_ : i∈Finset.range (n+1)) :
      IntegrableOn (G i) (Ioi (0:ℝ)) := by
    have ht := BP.ref_int (smaller hs (Nat.sub_le n i)) (by decide : (0:ℕ)≤2)
    simp only [pow_zero,mul_one] at ht
    exact ht.const_mul _
  have hu : IntegrableOn F (Ioi (0:ℝ)) := by
    have hq : IntegrableOn (fun y => ∑ i∈Finset.range (n+1), G i y) (Ioi (0:ℝ)) :=
      integrable_finset_sum _ hi
    refine hq.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' := T_pos s hy
    have hw := div_pos hτ hy'
    unfold F
    rw [mixed_volume hk hd hy' hτ,←positive_volume hk hd hw,←he _ hw.le,
      NI.reverse_sum hP hy',Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G
    ring
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (hp y hy).le) hu).mpr ?_
  exact (Measure.measure_Ioi_pos volume (0:ℝ)).trans_le (measure_mono
    (fun y hy => ⟨(hp y hy).ne',hy⟩))

end Planar.OU