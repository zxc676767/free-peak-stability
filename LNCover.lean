import LNMinimum

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LN
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ} {x y : Space n}

variable {U V : Set (Space n)}

def Covers (A B : Set (Space n)) (f g : Space n → ℝ) (U V : Set (Space n)) :=
  ∀ x ∈ A, ∀ y ∈ B, f x+g y = ⟪x,y⟫ → x ∈ U ∨ y ∈ V

theorem gap (h : Minimum A B f g) (ha : IsCompact A) (hb : IsCompact B)
    (hu : IsOpen U) (hv : IsOpen V) (hc : Covers A B f g U V) :
    ∃ ε>0, ∀ x ∈ A, ∀ y ∈ B, x ∉ U → y ∉ V → ε ≤ f x+g y-⟪x,y⟫ := by
  let W := (A \ U) ×ˢ (B \ V)
  let F := fun z : Space n × Space n => f z.1+g z.2-⟪z.1,z.2⟫
  have hk : IsCompact W := (ha.diff hu).prod (hb.diff hv)
  have hp (z : Space n × Space n) (hz : z ∈ W) : 0 < F z := by
    exact sub_pos.mpr (lt_of_le_of_ne (h.feasible z.1 hz.1.1 z.2 hz.2.1)
      fun he => (hc _ hz.1.1 _ hz.2.1 he.symm).elim hz.1.2 hz.2.2)
  by_cases hw : W.Nonempty
  · have hf : Continuous F :=
      ((h.first.comp continuous_fst).add (h.second.comp continuous_snd)).sub
        (continuous_fst.inner continuous_snd)
    obtain ⟨z,hz,h₀⟩ := hk.exists_isMinOn hw hf.continuousOn
    exact ⟨F z,hp z hz,fun x hx y hy hx' hy' =>
      h₀ (show (x,y) ∈ W from ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩)⟩
  exact ⟨1,one_pos,fun x hx y hy hx' hy' =>
    (hw ⟨(x,y),⟨hx,hx'⟩,⟨hy,hy'⟩⟩).elim⟩


theorem scalar_gap {a b ε d : ℝ} (h : ε ≤ a+b-d) : d ≤ a-ε+b := by linarith only [h]

theorem scalar_measure {a b ε u v : ℝ} (hε : 0<ε)
    (h : a+b ≤ a+u*ε-ε+(b+v*ε)) : 1 ≤ u+v := by
  apply le_of_mul_le_mul_right _ hε
  linarith only [h]

theorem step {ε : ℝ} (hA : volume.real A=1)
    (hu : MeasurableSet U) (hf : IntegrableOn f A)
    (hi : IntegrableOn (fun _ => ε) A) :
    (∫ x in A, f x+U.indicator (fun _ => ε) x - ε) =
      (∫ x in A, f x)+volume.real (U ∩ A)*ε-ε := by
  have hu' := hi.integrable.indicator hu
  have hui : IntegrableOn (fun x => f x + U.indicator (fun _ => ε) x) A :=
    hf.integrable.add hu'
  rw [integral_sub hui hi,integral_add hf hu',integral_indicator_const _ hu,
    measureReal_restrict_apply hu,setIntegral_const,hA,smul_eq_mul,smul_eq_mul,one_mul]

theorem step' {ε : ℝ} (hv : MeasurableSet V) (hg : IntegrableOn g B)
    (hj : IntegrableOn (fun _ => ε) B) :
    (∫ x in B, g x+V.indicator (fun _ => ε) x) =
      (∫ x in B, g x)+volume.real (V ∩ B)*ε := by
  rw [integral_add hg (hj.integrable.indicator hv),integral_indicator_const _ hv,
    measureReal_restrict_apply hv,smul_eq_mul]

/-- Test the minimum by a bounded two-valued perturbation on each side.
    The conjugation lemma licenses these discontinuous competitors. -/
theorem open_cover (h : Minimum A B f g) (ha : IsCompact A) (hb : IsCompact B)
    (hA : volume.real A=1) (hu : IsOpen U) (hv : IsOpen V)
    (hc : Covers A B f g U V) :
    1 ≤ volume.real (U ∩ A) + volume.real (V ∩ B) := by
  obtain ⟨ε,hε,hg⟩ := gap h ha hb hu hv hc
  let e := fun _ : Space n => ε
  let u := fun x => f x + U.indicator e x - ε
  let v := fun y => g y + V.indicator e y
  have hi : IntegrableOn e A := integrableOn_const.mpr (Or.inr ha.measure_lt_top)
  have hj : IntegrableOn e B := integrableOn_const.mpr (Or.inr hb.measure_lt_top)
  have hu' := hi.integrable.indicator hu.measurableSet
  have hv' := hj.integrable.indicator hv.measurableSet
  have hf := h.first.continuousOn.integrableOn_compact (μ:=volume) ha
  have ht := h.second.continuousOn.integrableOn_compact (μ:=volume) hb
  have he : Test A B u v := by
    refine ⟨?_,?_,(hf.integrable.add hu').sub hi.integrable,ht.integrable.add hv'⟩
    · intro x hx y hy
      have h₁ := h.feasible x hx y hy
      change ⟪x,y⟫ ≤ f x + U.indicator e x - ε + (g y + V.indicator e y)
      by_cases hu₁ : x ∈ U
      · rw [indicator_of_mem hu₁,show e x = ε from rfl,add_sub_cancel_right]
        by_cases hv₁ : y ∈ V
        · rw [indicator_of_mem hv₁,show e y = ε from rfl,← add_assoc]
          exact h₁.trans (le_add_of_nonneg_right hε.le)
        rw [indicator_of_not_mem hv₁,add_zero]
        exact h₁
      rw [indicator_of_not_mem hu₁,add_zero]
      by_cases hv₁ : y ∈ V
      · rw [indicator_of_mem hv₁,show e y = ε from rfl]
        exact h₁.trans_eq (by abel)
      rw [indicator_of_not_mem hv₁,add_zero]
      exact scalar_gap (hg x hx y hy hu₁ hv₁)
    obtain ⟨M,hM⟩ := Bdd.of_cont hb h.second
    refine ⟨M+ε,fun y hy => (abs_add_le _ _).trans (add_le_add (hM y hy) ?_)⟩
    by_cases hy' : y ∈ V
    · simp [e,hy',abs_of_pos hε]
    simp [hy',hε.le]
  have hm := h.minimal u v he
  simp only [score,u,v,e] at hm
  rw [step hA hu.measurableSet hf hi,step' hv.measurableSet ht hj] at hm
  exact scalar_measure hε hm

theorem cover (h : Minimum A B f g) (ha : IsCompact A) (hb : IsCompact B)
    (hA : volume.real A=1) (hc : Covers A B f g U V) :
    (1:ℝ≥0∞) ≤ volume U + volume V := by
  by_contra! hlt
  obtain ⟨U',hu,hu',he⟩ := U.exists_isOpen_lt_of_lt (μ:=volume) _
    (lt_tsub_iff_right.mpr hlt)
  obtain ⟨V',hv,hv',hf⟩ := V.exists_isOpen_lt_of_lt (μ:=volume) _
    (lt_tsub_iff_left.mpr (lt_tsub_iff_right.mp he))
  have hh := lt_tsub_iff_left.mp hf
  have ht := hh.trans ENNReal.one_lt_top
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp ht
  have hr := (ENNReal.toReal_lt_toReal ht.ne ENNReal.one_ne_top).mpr hh
  rw [ENNReal.toReal_add h₁.ne h₂.ne,ENNReal.toReal_one] at hr
  have hc' : Covers A B f g U' V' := fun x hx y hy he =>
    (hc x hx y hy he).imp (fun a => hu a) (fun b => hv b)
  have hu₂ : volume.real (U' ∩ A) ≤ volume.real U' :=
    measureReal_mono inter_subset_left h₁.ne
  have hv₂ : volume.real (V' ∩ B) ≤ volume.real V' :=
    measureReal_mono inter_subset_left h₂.ne
  exact (not_le.mpr hr) ((open_cover h ha hb hA hu' hv' hc').trans (add_le_add hu₂ hv₂))

theorem potential_exists (ha : IsCompact A) (hb : IsCompact B) (hc : Convex ℝ A)
    (hA : volume.real A=1) (hB : volume.real B=1) :
    ∃ f g, Potential A B f g := by
  obtain ⟨f,g,h⟩ := minimum_exists ha hb hc hA hB
  exact ⟨f,g,h.first,h.second,h.convex,h.feasible,fun _ _ hc' => cover h ha hb hA hc'⟩

end Planar.LN

