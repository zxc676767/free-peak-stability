import BEKSequence
import BEKShape
import BEZGlobal
import BEJShape
import NCBudget
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEK
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}


theorem models (hs : 0<1+((m+2:ℕ):ℝ)*s) : ModelBound m s := by
  intro K F p A B H d ha hp he
  exact BDZ.model_le hs ha he (BEY.forget (BEZ.aligned hs ha hp))

/-- A subsequence criterion for the original distance ratio, with no
hypothesis on availability of comparisons, models, or a particular frame. -/
theorem extremal_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) :
    Tendsto (fun j => FP.dist s (P j)/Real.sqrt (V.errorV s (P j))) atTop (𝓝 (BDP.C m s)) ↔
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ K F p Q, Frame s u v (P ∘ φ ∘ ψ) K F p Q ∧
        0<OR.relaxed K F ∧ IGH.model s K F p=BDP.C m s ∧
        Spent m s u v (P ∘ φ ∘ ψ) (OR.relaxed K F) ∧
        Tendsto (loss s (P ∘ φ ∘ ψ) Q) atTop (𝓝 0) :=
  best_iff hs h (models hs) hf

theorem extremal_all_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) :
    Best s P (BDP.C m s) ↔ AllFrames s u v P :=
  best_all_iff hs h (models hs) hf

/-- One pair of roots with the refinement property forces saturation
for all choices of roots, including the full-sequence height profile. -/
theorem criterion (hs : 0<1+((m+2:ℕ):ℝ)*s) (hf : Tendsto P atTop (near (m+2) s)) :
    (Best s P (BDP.C m s) ↔ ∃ u v, Roots (m+2) s u v ∧ Refines s u v P) ∧
    (Best s P (BDP.C m s) ↔ ∀ u v, Roots (m+2) s u v →
      AllFrames s u v P ∧ Spent m s u v P (OT.constant s u v)⁻¹) := by
  obtain ⟨u,v,h⟩ := roots_exist (by omega) hs
  refine ⟨⟨fun hr => ⟨u,v,h,(best_iff hs h (models hs) hf).mp hr⟩,?_⟩,
    ⟨fun hr _ _ h' => ⟨(extremal_all_iff hs h' hf).mp hr,profile hs h' (models hs) hf hr⟩,
      fun hw => (extremal_all_iff hs h hf).mpr (hw u v h).1⟩⟩
  rintro ⟨a,b,hab,hb⟩
  exact hb.best hab

/-- Optimality is attained by an actual limiting marked trace. -/
theorem attained (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    ∃ P : ℕ → Space (m+2) → ℝ, Tendsto P atTop (near (m+2) s) ∧
      Best s P (BDP.C m s) ∧ ∃ K F p Q, Frame s u v P K F p Q ∧ Saturated s u v P K F p Q := by
  obtain ⟨R,hR,hr⟩ := BAQ.critical hs
  rw [(BEZ.global hs).1] at hr
  obtain ⟨φ,hφ,K,F,p,Q,hw⟩ := extract hs h hR
  have hb : Best s (R ∘ φ) (BDP.C m s) := hr.comp hφ.tendsto_atTop
  exact ⟨R ∘ φ,hR.comp hφ.tendsto_atTop,hb,K,F,p,Q,hw,(hw.best_iff hs h (models hs)).mp hb⟩

/-- Every optimal mark of the same trace, including those on nontrivial faces,
is approximable by genuine marked samples in which both bodies are polytopes. -/
theorem geometric (hs : 0<1+((m+2:ℕ):ℝ)*s) (hw : Frame s u v P K F p Q)
    (hz : Saturated s u v P K F p Q) :
    p∈positions s K F ∧ IsCompact (positions s K F) ∧ IsExtreme ℝ K (positions s K F) ∧
    (∃ q∈K.extremePoints ℝ, q∈positions s K F ∧ ICW.contact K p ⊆ ICW.contact K q) ∧
    (∀ q∈positions s K F, BEJ.Shape s K q) ∧
    (∀ q∈K, q∈positions s K F ↔ ∃ z∈K.extremePoints ℝ, z∈positions s K F ∧
      ICW.contact K q ⊆ ICW.contact K z ∧ SameMass s K F q z) := by
  obtain ⟨A,B,H,ha⟩ := hw.aligned
  obtain ⟨hp,hc,he,hz'⟩ := hw.positions hz hs (models hs)
  exact ⟨hp,hc,he,hz',fun _ hq => BEJ.extremal hs (BDZ.positive hs) hz.1 ha.unit hq.2
    (BEZ.aligned hs ha hq.1),fun _ hq => position_iff hs (models hs) ha hz.1 hq⟩

/-- For an external deficit allowance, exhaustion of the allowance is the
only additional condition. Individual zero deficits are permitted. -/
theorem budget_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    {ε : ℕ → ℝ} (hf : ∀ j, Law s (P j)) (hε : ∀ j, 0<ε j)
    (ht : Tendsto ε atTop (𝓝 0)) (hb : ∀ j, V.errorV s (P j) ≤ ε j) :
    Tendsto (fun j => FP.dist s (P j)/Real.sqrt (ε j)) atTop (𝓝 (BDP.C m s)) ↔
      Tendsto (fun j => V.errorV s (P j)/ε j) atTop (𝓝 1) ∧ Refines s u v P := by
  have hn : 0<m+2 := by omega
  have he (j) : 0≤V.errorV s (P j) := sub_nonneg.mpr ((hf j).var_sharp hn hs).1
  have h₀ (j) := (FS.zero_free (hf j) hn hs).mpr
  have hu (b) (hc : BDP.C m s<b) : ∀ᶠ j in atTop,
      JD.quotient (fun j => FP.dist s (P j)) (fun j => V.errorV s (P j)) j < b := by
    obtain ⟨ρ,hρ,hg⟩ := JS.near_iff.mp (BAQ.upper_local hs ((BEZ.global hs).1.trans_lt hc))
    filter_upwards [(squeeze_zero he hb ht).eventually (eventually_lt_nhds hρ)] with j hj
    rcases (he j).eq_or_lt with hz|hz
    · simp only [JD.quotient,h₀ j hz.symm,zero_div]
      exact (BDZ.positive hs).trans hc
    exact hg _ (hf j) ⟨hz,hj⟩
  exact (JD.budget (F:=fun j => FP.dist s (P j)) (BDZ.positive hs) he hε hb h₀ hu).trans
    (and_congr_right fun hx =>
      best_iff hs h (models hs) (NC.near_sequence (by omega) hs hf hε ht hb hx))

end Planar.BEK
