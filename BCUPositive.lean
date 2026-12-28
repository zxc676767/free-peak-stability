import BCUPrism

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCU
open Dimension NP BAP BCF BCW
variable {n : ℕ} {F K : Set (Space (n+1))}
  {e e' : NI.Chart n} {p : Space (n+1)} {b z z' : ℝ} {l : Dual (n+1)}
variable {ι : Type*} {v : ι → Dual (n+1)} {h m m' : ι → ℝ}

theorem tangent_neighborhood [Finite ι] {i : ι}
    (hk : ∀ x, x∈K ↔ ∀ j, v j x≤h j) (he : ∀ x, (e x).1=v i x)
    (hp : v i p=h i) (hs : ∀ j, j≠i → v j p<h j) :
    tangential e (face K (v i) (h i)) ∈ 𝓝 (e p).2 := by
  let f := fun y => e.symm (h i,y)
  have hc : Continuous f := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h₀ : f (e p).2=p := by
    unfold f
    rw [←hp,←he,Prod.mk.eta,e.symm_apply_apply]
  have hh : ∀ᶠ y in 𝓝 (e p).2, ∀ j, j≠i → v j (f y)<h j := by
    apply eventually_all.mpr
    intro j
    by_cases hji : j=i
    · exact Eventually.of_forall fun _ h' => False.elim (h' hji)
    have h₁ : v j (f (e p).2)<h j := h₀.symm ▸ hs j hji
    exact (((v j).continuous.comp hc).tendsto _ |>.eventually_lt_const h₁).mono
      fun _ hh' _ => hh'
  refine mem_of_superset hh ?_
  intro y hy
  have ha : v i (f y)=h i := by
    unfold f
    rw [←he,e.apply_symm_apply]
  refine ⟨f y,⟨(hk _).mpr ?_,ha⟩,?_⟩
  · intro j
    by_cases hji : j=i
    · subst j
      exact ha.le
    exact (hy j hji).le
  exact congrArg Prod.snd (e.apply_symm_apply (h i,y))

theorem positive [Finite ι] (hk : IsCompact K) (hf : Facets K v h m) (i : ι) : 0<m i := by
  obtain ⟨hr,q,_,E,Z,_,hq,hs,hz,_,he,hm⟩ := hf
  have hc : IsCompact (face K (v i) (h i)) :=
    hk.inter_right (isClosed_eq (v i).continuous continuous_const)
  have hp := Measure.measure_pos_of_mem_nhds volume (tangent_neighborhood hr (he i) (hq i) (hs i))
  rw [hm]
  exact div_pos (ENNReal.toReal_pos hp.ne'
    (compact_tangent hc (E i)).measure_lt_top.ne) (hz i)

end Planar.BCU



