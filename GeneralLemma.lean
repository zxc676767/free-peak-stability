import GeneralPrefix

/-! Lemma 8.5 for general bounded continuous moment differences.
B gives a convex extension of t z(t) through the terminal endpoint.
The values of z and w outside the open interval are immaterial. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

private theorem scalar_moment {z z' : ℝ → ℝ} (he : EqOn z' z J)
    {r : ℝ} (h : (∫ t in J, z t * t^r) = 0) (a : ℝ) :
    (∫ t in J, (a*t^r)*z' t) = 0 := by
  calc
    _ = ∫ t in J, a * (z t * t^r) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [he ht]
      ring
    _ = _ := by rw [integral_const_mul,h,mul_zero]

/-- The non-strict and strict conclusions, plus the equality criterion
for strictly convex terminal averages. Continuity of w on (0,1) suffices. -/
theorem lemma85 {q b : ℝ} {z w B : ℝ → ℝ} (hq : 0 < q) (hb : b ∈ Ioo (0:ℝ) 1)
    (hbound : ∃ M : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, |z t| ≤ M)
    (hc : ContinuousOn z (Ioo (0:ℝ) 1))
    (h0 : (∫ t in Ioo (0:ℝ) 1, z t * t^(q-1)) = 0)
    (h1 : (∫ t in Ioo (0:ℝ) 1, z t * t^q) = 0)
    (hl : MonotoneOn z (Ioo 0 b))
    (hbconv : ConvexOn ℝ (Icc b 1) B) (hend : B 1 ≤ 0)
    (hB : ∀ t ∈ Ico b 1, B t = t*z t)
    (hw : ContinuousOn w (Ioo (0:ℝ) 1))
    (hi : IntegrableOn (fun t : ℝ => t^(q-1)*w t) (Ioo 0 1))
    (ha : ConvexOn ℝ (Ioo 0 1) (avg q w)) :
    (∫ t in Ioo (0:ℝ) 1, z t * w t * t^(q-1)) ≤ 0 ∧
    (StrictConvexOn ℝ (Ioo b 1) (avg q w) →
      ((¬ ∀ t ∈ Ioo (0:ℝ) 1, z t = 0) →
        (∫ t in Ioo (0:ℝ) 1, z t * w t * t^(q-1)) < 0) ∧
      ((∫ t in Ioo (0:ℝ) 1, z t * w t * t^(q-1)) = 0 ↔
        ∀ t ∈ Ioo (0:ℝ) 1, z t = 0)) := by
  classical
  let v := J.piecewise z (fun _ => 0)
  have he : EqOn v z J := fun _ ht => by simp [v,ht]
  have hz : Nice v := by
    obtain ⟨M,hM⟩ := hbound
    refine ⟨hc.measurable_piecewise continuousOn_const measurableSet_Ioo,M,?_⟩
    intro t ht
    rw [he ht]
    exact hM t ht
  have hv (t : ℝ) (ht : t ∈ J) : ContinuousAt v t := by
    apply (hc.continuousAt (isOpen_Ioo.mem_nhds ht)).congr
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (he hu).symm
  have hm : MonotoneOn v (Ioo 0 b) := by
    have sub : Ioo (0:ℝ) b ⊆ J := Ioo_subset_Ioo le_rfl hb.2.le
    intro x hx y hy h
    rw [he (sub hx),he (sub hy)]
    exact hl hx hy h
  have hB' (t : ℝ) (ht : t ∈ Ico b 1) : B t = t*v t := by
    rw [he (show t ∈ J from ⟨hb.1.trans_le ht.1,ht.2⟩)]
    exact hB t ht
  have hk : Kernel q w :=
    ⟨fun _ ht => hw.continuousAt (isOpen_Ioo.mem_nhds ht),hi⟩
  have eq : (∫ t in Ioo (0:ℝ) 1, z t * w t * t^(q-1)) = (∫ t in J, v t * wt q w t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [he ht,wt]
    ring
  rw [eq]
  by_cases hne : ∀ t ∈ J, z t = 0
  · have e : (∫ t in J, v t * wt q w t) = 0 := by
      rw [← eq]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [hne t ht]
    exact ⟨e.le,fun _ => ⟨fun hn => (hn hne).elim,iff_of_true e hne⟩⟩
  · have hne' : ¬ ∀ t ∈ J, v t = 0 := fun h => hne (fun t ht => (he ht).symm.trans (h t ht))
    obtain ⟨hweak,hstrong⟩ := prefix_of_nice hb hq hz hv
      (scalar_moment he h0 q) (scalar_moment he h1 (q+1)) hne' hm hbconv hend hB' hk ha
    exact ⟨hweak,fun hs => ⟨fun _ => hstrong hs,iff_of_false (hstrong hs).ne hne⟩⟩

end Planar.Compare
