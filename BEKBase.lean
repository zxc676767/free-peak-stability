import BDZResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEK
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}


/-- The only comparison estimate needed from the marked-body argument.
Zero-energy traces are handled separately. -/
def ModelBound (m : ℕ) (s : ℝ) : Prop :=
  ∀ {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ} {p : Space (m+2)}
    {A B H : ℕ → Set (Space (m+2))} {d : ℕ → ℝ},
    Aligned K A B H d F → p∈K → 0<OR.relaxed K F → IGH.model s K F p≤BDP.C m s

theorem of_tests (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (ht : ∀ {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ} {p : Space (m+2)}
      {A B H : ℕ → Set (Space (m+2))} {d : ℕ → ℝ},
      Aligned K A B H d F → p∈K → 0<OR.relaxed K F →
      ∀ {X Y Z}, BDN.Marked K p 2 F (OR.relaxed K F) X Y Z →
      BDZ.Tests m s (IGM.peak s K F p) (OR.relaxed K F)) : ModelBound m s := by
  intro K F p A B H d ha hp he
  obtain ⟨X,Y,Z,hz⟩ := BDN.aligned ha hp
  exact BDZ.model_le hs ha he (ht ha hp he hz)

/-- A comparison sequence is part of the frame. Its asymptotic cost is
specified by the model, without assuming optimality for the original inputs. -/
structure Frame (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) (K : Set (Space (m+2)))
    (F : Dir (m+2) → ℝ) (p : Space (m+2)) (Q : ℕ → Space (m+2) → ℝ) : Prop where
  point : p∈K
  aligned : ∃ A B H, Aligned K A B H (BAH.rate s P) F
  budget : OW.Budget s u v P (OR.relaxed K F)
  laws : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s
  cost : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
    (𝓝 (factor s u v*IGM.peak s K F p/2))

/-- The equality conditions separate model maximality, exhaustion of the
height budget, and the loss of the chosen comparison sequence. -/
def Saturated (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) (K : Set (Space (m+2)))
    (F : Dir (m+2) → ℝ) (p : Space (m+2)) (Q : ℕ → Space (m+2) → ℝ) : Prop :=
  0<OR.relaxed K F ∧ IGH.model s K F p = BDP.C m s ∧
  Spent m s u v P (OR.relaxed K F) ∧ Tendsto (loss s P Q) atTop (𝓝 0)

theorem extract (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ K F p Q, Frame s u v (P ∘ φ) K F p Q := by
  obtain ⟨φ,K,F,p,A,B,H,hφ,hp,ha,hb,Q,hQ,ht⟩ := BAG.sequence hs h hf
  exact ⟨φ,hφ,K,F,p,Q,hp,⟨A,B,H,ha⟩,hb,hQ,ht⟩

theorem Frame.best_iff (hw : Frame s u v P K F p Q)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hm : ModelBound m s) :
    Best s P (BDP.C m s) ↔ Saturated s u v P K F p Q := by
  obtain ⟨A,B,H,ha⟩ := hw.aligned
  have heq := BAR.equality hs h ha hw.budget hw.laws hw.cost
  constructor
  · intro hr
    obtain ⟨he,h₁,h₂⟩ := BAR.bounds hs h ha hw.budget hw.laws hw.cost hr (BDZ.positive hs)
    have he' := le_antisymm (hm ha hw.point he) (h₁.trans h₂)
    exact ⟨he,he',(heq he).mp (he'.symm ▸ hr)⟩
  rintro ⟨he,hc,h'⟩
  rw [←hc]
  exact (heq he).mpr h'

theorem Frame.energy (hw : Frame s u v P K F p Q)
    (hz : Saturated s u v P K F p Q) :
    OR.relaxed K F=(OT.constant s u v)⁻¹ := by
  have ht := hw.budget.2.2.mpr hz.2.2.1
  exact eq_inv_of_mul_eq_one_right ht

theorem Frame.cost_eq (hw : Frame s u v P K F p Q)
    (hz : Saturated s u v P K F p Q) (h : Roots (m+2) s u v) :
    factor s u v*IGM.peak s K F p/2 = BDP.C m s := by
  obtain ⟨A,B,H,ha⟩ := hw.aligned
  have ht : factor s u v ^ 2 * OR.relaxed K F = 1 := by
    rw [factor_sq]
    exact hw.budget.2.2.mpr hz.2.2.1
  have he := BAR.split ha hz.1 (factor s u v) s p
  rw [(BAR.saturated (factor_pos h) hz.1).mpr ht,mul_zero] at he
  exact (sub_eq_zero.mp he).symm.trans hz.2.1

end Planar.BEK
