import LIBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LI

variable {n : ℕ} {A B : Set (E n)} {x y : Z n} {a b t u v z : ℝ}

/-- Closed upper caps project to compact sets. The argument includes
abscissae on the boundary of an arbitrary compact base. -/
theorem regular (ha : IsCompact A) {g : Z n → ℝ} {F : E n → ℝ} (hF : Continuous F)
    (hz : ∀ x∉base A, g x=0)
    (hb : ∀ x∈base A, ∀ y, (x,y)∈A → F (x,y)≤g x)
    (he : ∀ x∈base A, ∃ y, (x,y)∈A ∧ F (x,y)=g x) :
    Measurable g ∧ IntegrableOn g (base A) := by
  have hA := (base_compact ha).measurableSet
  have hm : Measurable g := by
    apply measurable_of_Ici
    intro y
    let S := A ∩ {p | y≤F p}
    have hs : IsCompact S := ha.inter_right (isClosed_le continuous_const hF)
    have hu : g ⁻¹' Ici y = (base A ∩ base S) ∪
        ((base A)ᶜ ∩ {x | y ≤ (0:ℝ)}) := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq]
      by_cases hx : x ∈ base A
      · simp only [hx,true_and,not_true_eq_false,false_and,or_false]
        constructor
        · intro h
          obtain ⟨z,hz',hg⟩ := he x hx
          exact ⟨(x,z),⟨hz',h.trans_eq hg.symm⟩,rfl⟩
        rintro ⟨⟨a,b⟩,⟨h₁,h₂⟩,h₃⟩
        change a=x at h₃
        subst a
        exact le_trans (show y≤F (x,b) from h₂) (hb x hx b h₁)
      simp [hx,hz x hx]
    rw [hu]
    exact (hA.inter (base_compact hs).measurableSet).union
      (hA.compl.inter (isClosed_le continuous_const continuous_const).measurableSet)
  refine ⟨hm,?_⟩
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn hF.continuousOn
  have hC : IntegrableOn (fun _ : Z n => R) (base A) :=
    integrableOn_const.mpr (Or.inr (base_compact ha).measure_lt_top)
  apply hC.integrable.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) hA] with x hx
  obtain ⟨y,hy,hg⟩ := he x hx
  rw [← hg]
  exact hR _ hy

theorem regularHi (ha : IsCompact A) : Measurable (hi A) ∧ IntegrableOn (hi A) (base A) := by
  refine regular ha continuous_snd (fun _ hx => (outside hx).1) ?_ ?_
  · exact fun _ _ _ hy => (bounds ha hy).2
  exact fun _ hx => ⟨_,top ha hx,rfl⟩

theorem regularLo (ha : IsCompact A) : Measurable (lo A) ∧ IntegrableOn (lo A) (base A) := by
  refine regular ha continuous_snd.neg (fun _ hx => (outside hx).2) ?_ ?_
  · intro x _ y hy
    change -y ≤ lo A x
    linarith only [(bounds ha hy).1]
  exact fun _ hx => ⟨_,bottom ha hx,neg_neg _⟩

theorem measHi (ha : IsCompact A) : Measurable (hi A) := (regularHi ha).1
theorem measLo (ha : IsCompact A) : Measurable (lo A) := (regularLo ha).1
theorem intHi (ha : IsCompact A) : IntegrableOn (hi A) (base A) := (regularHi ha).2
theorem intLo (ha : IsCompact A) : IntegrableOn (lo A) (base A) := (regularLo ha).2

end Planar.LI
