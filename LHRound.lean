import LHRect

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

/-- A uniform enclosing compact set after an area-preserving linear change.
The proof uses a chord in a vertical profile, without an ellipsoid theorem. -/
theorem round :
    ∃ S : Set (Space 2), IsCompact S ∧ ∀ A : Set (Space 2), PR.Solid A → volume.real A=1 →
      0∈A → ∃ m : Map₂, MeasurePreserving m volume volume ∧ m '' A ⊆ S := by
  obtain ⟨e,he⟩ := coordinates₂
  refine ⟨e '' Metric.closedBall 0 8,(isCompact_closedBall ..).image e.continuous,?_⟩
  intro A hA ha h₀
  have hB := pre_body e hA
  have hv : volume.real (e ⁻¹' A)=1 := by
    rw [Measure.real,he.measure_preimage hA.compact.measurableSet.nullMeasurableSet]
    exact ha
  let Q := KG.profile hB.compact hB.convex (by rw [hv];norm_num)
  obtain ⟨m,hm,hq⟩ := Frame.frame Q hv (by simpa)
  have hs : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  refine ⟨(e.symm.trans m).trans e,he.comp (hm.comp hs),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨m (e.symm x),by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hq _ (by simpa),rfl⟩

theorem normalized_level (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    ∃ S : Set (Space 2), IsCompact S ∧
    ∀ᶠ f in near 2 s, ∃ (z : Space 2) (m : Map₂), MeasurePreserving m volume volume ∧
      let B := m '' H s u v f z v
      Body B ∧ 0∈B ∧ B ⊆ S := by
  obtain ⟨S,hS,hb⟩ := round
  refine ⟨S,hS,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h] with f hf hk
  have hv := h.lo.trans h.hi
  have ht := MT.T_mem s hv
  have hl : PR.Solid (BP.K s f (T s v)) := PR.level_solid hf.1 (PR.time_pos ht)
  obtain ⟨z,hz⟩ := hl.nonempty
  have h₀ : 0 ∈ H s u v f z v := by
    rw [H,HG.body,mem_setOf_eq,smul_zero,add_zero]
    exact hz
  have hu := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  have hd := HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z ht
  obtain ⟨m,hm,hs'⟩ := hb _ hd hu h₀
  exact ⟨z,m,hm,body (solid_image hm hd),⟨0,h₀,map_zero m⟩,hs'⟩

end Planar.LH
