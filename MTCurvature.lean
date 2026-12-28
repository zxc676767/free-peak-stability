import MTInterchange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

theorem curvature_dual (hd : Dom I) (h : Adm I R) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (hd1 : ∀ S, Adm I S → 0 ≤ ∫ t in I, g t*S t)
    (hd2 : (∫ t in I,g t*R t) = 0) :
    ∃ (α β : ℝ) (ν : Measure ℝ), 0 ≤ α ∧ 0 ≤ β ∧
      (0 < α → (∫ t in I,g t)=0) ∧ (0 < β → (∫ t in I,g t*t)=0) ∧
      (∀ᵐ a ∂ν, a ∈ I ∧ H I g a = 0) ∧
      (∀ t ∈ I, Integrable (fun a => min t a) ν ∧
        R t = α + β*t + ∫ a, min t a ∂ν) := by
  obtain ⟨α,β,a,hα,hβ,ha,ha',he⟩ := h.represent hd
  have hnn (u) : 0 ≤ a u := (ha' u).elim (fun h => h.ge) (fun h => (hd.pos _ h).le)
  have he' := parts_swap hd h hg hi hα hβ ha hnn he
  have hi0 : 0 ≤ ∫ t in I, g t := by
    simpa using hd1 (fun _ => 1) ⟨fun _ _ => zero_le_one,fun _ _ _ _ _ => le_rfl,
      concaveOn_const _ hd.convex⟩
  have hi1 := hd1 (fun t => t) ⟨fun t ht => (hd.pos t ht).le,fun _ _ _ _ h => h,concaveOn_id hd.convex⟩
  have hn (u) : 0 ≤ H I g (a u) := hd1 _ (kernel_adm hd (hnn u))
  have h2 : 0 ≤ ∫ u in Ioi (0:ℝ), H I g (a u) := integral_nonneg hn
  have h0 := mul_nonneg hα hi0
  have h1 := mul_nonneg hβ hi1
  let μ := (volume.restrict (Ioi (0:ℝ))).map a
  have hz : (fun u => H I g (a u)) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg hn he'.1).mp (by linarith only [hd2,he'.2,h0,h1,h2])
  have hv : ∀ᵐ u ∂μ, H I g u = 0 :=
    (ae_map_iff ha.aemeasurable (measurableSet_eq_fun
      (H_regular hd hg hi).1.cont.measurable measurable_const)).mpr hz
  refine ⟨α,β,μ.restrict I,hα,hβ,?_,?_,?_,?_⟩
  · intro hp
    apply (mul_eq_zero.mp (show α * (∫ t in I,g t) = 0 from ?_)).resolve_left hp.ne'
    linarith only [hd2,he'.2,h0,h1,h2]
  · intro hp
    apply (mul_eq_zero.mp (show β * (∫ t in I,g t*t) = 0 from ?_)).resolve_left hp.ne'
    linarith only [hd2,he'.2,h0,h1,h2]
  · exact (ae_restrict_mem hd.isOpen.measurableSet).and (ae_restrict_of_ae hv)
  intro t ht
  have hm : Measurable (fun u => min t u) := measurable_const.min measurable_id
  have hj : Integrable (fun u => min t u) μ :=
    (integrable_map_measure hm.aestronglyMeasurable ha.aemeasurable).mpr (he t ht).1
  refine ⟨hj.integrableOn,?_⟩
  rw [← integral_indicator hd.isOpen.measurableSet,integral_map ha.aemeasurable
    (hm.indicator hd.isOpen.measurableSet).aestronglyMeasurable,(he t ht).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rcases ha' u with h'|h'
  · simp [h',indicator,min_eq_right (hd.pos t ht).le]
  rw [indicator_of_mem h']

end Planar.MT
