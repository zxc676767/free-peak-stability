import JYLayer

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

/-- A superlevel of the likelihood ratio, as a restriction of U.
The three alternatives stand for zero weight, the full endpoint, or
an ordinary positive cutoff. -/
theorem initial (hr : MT.Adm (BP.interval s) R) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : 0 < u) :
    let μ := U_law n s
    let g := ell n s R
    let a := sSup (cap g u)
    (weight μ g u = 0 ∧ component μ g u = Measure.dirac 0) ∨
    (weight μ g u = 1 ∧ component μ g u = μ) ∨
    (a ∈ BP.interval s ∧ weight μ g u = ENNReal.ofReal (TL.F n s a) ∧
      component μ g u = HR.given μ (Iic a)) := by
  intro μ g a
  haveI : IsProbabilityMeasure μ := U_prob hn hs
  by_cases hm : weight μ g u = 0
  · exact Or.inl ⟨hm,by simp [component,hm]⟩
  right
  rw [component,if_pos ⟨hu,hm⟩]
  by_cases hall : BP.interval s ⊆ cap g u
  · have he : cap g u =ᵐ[μ] univ := by
      filter_upwards [TL.U_mem n s] with t ht
      exact propext ⟨fun _ => trivial,fun _ => hall ht⟩
    have hv := (measure_congr he).trans measure_univ
    exact Or.inl ⟨hv,by rw [HR.given,hv,inv_one,one_smul,Measure.restrict_congr_set he,
      Measure.restrict_univ]⟩
  right
  have hd := MT.domain s
  have ha := ell_anti hr hs
  have hi : cap g u ⊆ BP.interval s := by
    intro t ht
    by_contra h
    have e : g t = 0 := if_neg h
    exact (not_le.mpr hu) ((show u < g t from ht).le.trans_eq e)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hall
  have hub : y ∈ upperBounds (cap g u) :=
    fun _ hx => le_of_not_ge fun h => hy' ((show u < g _ from hx).trans_le (ha hy (hi hx) h))
  have hne : (cap g u).Nonempty := nonempty_iff_ne_empty.mpr
    fun h => hm (by rw [weight,h,measure_empty])
  have hb : BddAbove (cap g u) := ⟨y,hub⟩
  obtain ⟨x,hx⟩ := (show (cap g u).Nonempty from hne)
  have hx' : a ∈ BP.interval s := hd.lower hy ((hd.pos _ (hi hx)).trans_le (le_csSup hb hx))
    (csSup_le hne hub)
  have he : cap g u =ᵐ[μ] Iic a := by
    filter_upwards [TL.U_mem n s,U_noatom n s a] with t ht ht'
    apply propext
    refine ⟨fun h => le_csSup hb h,fun h => ?_⟩
    obtain ⟨v,hv,htv⟩ := exists_lt_of_lt_csSup hne (lt_of_le_of_ne (show t ≤ a from h) ht')
    exact (show u < g v from hv).trans_le (ha ht (hi hv) htv.le)
  exact ⟨hx',(measure_congr he).trans (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm,
    by rw [HR.given,HR.given,measure_congr he,Measure.restrict_congr_set he]⟩

end Planar.JY
