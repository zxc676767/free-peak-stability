import QPCounter

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem refute_nine (hβ : β ∈ Ioo (0:ℝ) 1) :
    ¬ ∀ (P : Measure SeqR) (p : Family) (g : Series P p), PL.LC P →
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A → P.map A ≪ volume) →
      Tendsto (fun n => varN P p n / n) atTop (𝓝 β) →
      Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  intro hall
  obtain ⟨P,p,g,_,_,_,_,hl,_,hp,_,_,hv,_,_,_,_,hn,_⟩ := counterexample hβ
  exact hn (hall P p g hl hp hv)

theorem process_gap (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ (P : Measure SeqR) (p : Family), Series P p ∧ PL.LC P ∧
      Tendsto (fun n => varN P p n / n) atTop (𝓝 β) ∧
      ∃ t : ℝ, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
        varN P p n = β*n ∧ C/Real.sqrt n < |(laws P p n).real (Iic t) - QC.Phi t| := by
  obtain ⟨P,p,g,_,d,_,_,hl,_,_,_,_,hv,hmono,he,_,_,_,⟨t,δ,hδ,ht⟩,_⟩ := counterexample hβ
  refine ⟨P,p,g,hl,hv,t,fun C => ?_⟩
  have hh := (QS.sqrt_top.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    hmono.tendsto_atTop)).const_div_atTop C
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj,hj',hj''⟩ := ((hmono.tendsto_atTop.eventually (eventually_ge_atTop n)).and
    (ht.and (hh.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨d j,hj,(he j).2,lt_of_lt_of_le ?_ (le_abs_self _)⟩
  change C/Real.sqrt (d j) < δ at hj''
  exact hj''.trans (lt_sub_iff_add_lt'.mpr hj')

end Planar.QP
