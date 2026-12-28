import KGRaw

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

namespace Strip

variable (P : Strip A)

/-- Closed threshold sets arise by projecting compact caps. In particular
one needs no differentiability or endpoint regularity of either graph. -/
theorem regular {g : ℝ → ℝ} {F : E → ℝ} (hF : Continuous F)
    (hz : ∀ t∉Icc (0:ℝ) 1, g t=0)
    (hb : ∀ t∈Icc (0:ℝ) 1, ∀ y, (P.left+P.width*t,y)∈A → F (P.left+P.width*t,y)≤g t)
    (ha : ∀ t∈Icc (0:ℝ) 1, ∃ y, (P.left+P.width*t,y)∈A ∧ F (P.left+P.width*t,y)=g t) :
    Measurable g ∧ IntegrableOn g (Icc 0 1) := by
  have hm : Measurable g := by
    apply measurable_of_Ici
    intro y
    let S := A ∩ {p | y≤F p}
    let X := fun t => P.left+P.width*t
    have hs : IsCompact S := P.compact.inter_right (isClosed_le continuous_const hF)
    have he : g ⁻¹' Ici y = (Icc (0:ℝ) 1 ∩ X ⁻¹' (Prod.fst '' S)) ∪
        ((Icc (0:ℝ) 1)ᶜ ∩ {t | y ≤ (0:ℝ)}) := by
      ext t
      simp only [mem_preimage,mem_Ici,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq]
      by_cases ht : t ∈ Icc (0:ℝ) 1
      · simp only [ht,true_and,not_true_eq_false,false_and,or_false]
        constructor
        · intro h
          obtain ⟨z,hz,hg⟩ := ha t ht
          exact ⟨(X t,z),⟨hz,h.trans_eq hg.symm⟩,rfl⟩
        rintro ⟨⟨a,b⟩,⟨h₁,h₂⟩,h₃⟩
        change a=X t at h₃
        subst a
        exact le_trans (show y≤F (X t,b) from h₂) (hb t ht b h₁)
      simp [ht,hz t ht]
    rw [he]
    exact (measurableSet_Icc.inter
      ((hs.image continuous_fst).isClosed.measurableSet.preimage (by unfold X; fun_prop))).union
        (measurableSet_Icc.compl.inter (isClosed_le continuous_const continuous_const).measurableSet)
  refine ⟨hm,?_⟩
  obtain ⟨R,hR⟩ := P.compact.exists_bound_of_continuousOn hF.continuousOn
  have hC : IntegrableOn (fun _ : ℝ => R) (Icc 0 1) :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  apply hC.integrable.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  obtain ⟨y,hy,hg⟩ := ha t ht
  rw [← hg]
  exact hR _ hy

theorem regularHi : Measurable P.hi ∧ IntegrableOn P.hi (Icc 0 1) := by
  refine P.regular continuous_snd (fun t ht => (P.outside t ht).1) ?_ ?_
  · exact fun t ht y hy => ((P.slice t ht y).mp hy).2
  exact fun t ht => ⟨_,P.top ht,rfl⟩

theorem regularLo : Measurable P.lo ∧ IntegrableOn P.lo (Icc 0 1) := by
  refine P.regular continuous_snd.neg (fun t ht => (P.outside t ht).2) ?_ ?_
  · intro t ht y hy
    change -y ≤ P.lo t
    linarith only [((P.slice t ht y).mp hy).1]
  exact fun t ht => ⟨_,P.bottom ht,neg_neg _⟩

end Strip

end Planar.KG
