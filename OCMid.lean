import OCPair
import LHUpper
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}
open LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {b : Ω → ℝ}

variable {A B C : ℕ → Set (Space 2)} {w : ℕ → Space 2} {δ : ℕ → ℝ}
  {q : ℕ → ℕ} {U : Dual 2 → ℝ}

theorem test_exists (P : Set (Space 2)) (hP : LH.Body P) :
    ∃ e : E ≃L[ℝ] Space 2, ∃ M : LP.Data LP.base, M.test e (fun _ => 1) P := by
  obtain ⟨e,he⟩ := coordinates₂
  obtain ⟨M,_,hm⟩ := LP.surface_exists he hP
  exact ⟨e,M,fun A hA => by simpa using hm A hA⟩

theorem midpoint {A B : Set (Space 2)} (ha : PR.Solid A) (hb : PR.Solid B) (hp : LH.Body P) :
    2*mixed (JS.mix A B (1/2)) P = mixed A P+mixed B P := by
  have h := LH.body ha
  have g := LH.body hb
  rw [JS.mix,show (1:ℝ)-1/2=1/2 by norm_num,LH.add (h.smul _) (g.smul _) hp,
    LH.smul h hp (by norm_num : (0:ℝ)≤1/2),LH.smul g hp (by norm_num : (0:ℝ)≤1/2)]
  ring

theorem at_second (hA : ∀ j, PR.Solid (A j)) (hB : ∀ j, PR.Solid (B j))
    (hK : PR.Solid K) (hu : Continuous U) (ht : Tracks A B w δ q U)
    (hd : Tendsto (fun j => hausdorffDist K (JS.mix (A (q j)) (B (q j)) (1/2))) atTop (𝓝 0))
    (hp : ∀ j, 0<δ j) (hδ : Tendsto (δ ∘ q) atTop (𝓝 0)) (hP : LH.Body P) :
    Tendsto (fun j => mixed (B (q j)) P) atTop (𝓝 (mixed K P)) := by
  obtain ⟨e,M,hm⟩ := test_exists _ hP
  have hw : Weight LP.base (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hl := (pass hA hB hu ht hw hm).mul hδ
  rw [mul_zero] at hl
  have hc (i) : LH.Body (JS.mix (A i) (B i) (1/2)) :=
    ((LH.body (hA i)).smul _).add ((LH.body (hB i)).smul _)
  have h := LH.mixed_fixed (LH.body hK) hP (Eventually.of_forall fun j => hc (q j)) hd
  have he := h.sub (hl.div_const 2)
  rw [zero_div,sub_zero,LH.symm P K] at he
  refine he.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,div_mul_cancel₀ _ (hp _).ne',LH.symm P _]
  linarith only [midpoint (hA (q j)) (hB (q j)) hP]

end Planar.OC
