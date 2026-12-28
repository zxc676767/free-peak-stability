import OCTransfer
import LXCriterion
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
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

def width (s u v : ℝ) := LA.w s 0 u - LA.w s 0 v

def response (s u v : ℝ) (U : Dual 2 → ℝ) (P : Set (Space 2)) : ℝ :=
  if h : LH.Body P then
    let e := (test_exists P h).choose
    let M := (test_exists P h).choose_spec.choose
    (∫ ω, act M e (fun _ => 1) U ω ∂LP.base) / width s u v
  else 0

def view (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → LH.Map₂)
    (Z : ℕ → Space 2) (i : ℕ) (P : Set (Space 2)) :=
  (mixed (normalized (F i) u (m i) (Z i)) P-mixed (normalized (F i) v (m i) (Z i)) P) /
    (Real.sqrt (V.errorV s (F i))*LH.span s u v (F i))

def Limit (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → LH.Map₂)
    (Z w : ℕ → Space 2) (K : Set (Space 2)) (U : Dual 2 → ℝ) : Prop :=
  let A := fun i => normalized (F i) u (m i) (Z i)
  let B := fun i => normalized (F i) v (m i) (Z i)
  let δ := fun i => Real.sqrt (V.errorV s (F i))
  Tendsto F atTop (near 2 s) ∧
  (∀ i, MeasurePreserving (m i) volume volume) ∧
  (∀ i, PR.Solid (A i)) ∧ (∀ i, PR.Solid (B i)) ∧ (∀ i, 0<δ i) ∧
  PR.Solid K ∧ volume.real K=1 ∧
  Tendsto (fun j => hausdorffDist K (mix (A j) (B j) (1/2))) atTop (𝓝 0) ∧
  Continuous U ∧ Tracks A B w δ id U

theorem converges (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) (hw : Weight μ b R) (hp : M.test e b P) :
    Tendsto (fun j => view s u v F m Z j P) atTop
      (𝓝 ((∫ ω, act M e b U ω ∂μ) / width s u v)) := by
  obtain ⟨hf,_,ha,hb,_,_,_,_,hu,ht⟩ := ht
  have hn : 0<width s u v := sub_pos.mpr (LA.w_strict (s:=s) le_rfl h.lo h.hi)
  have hh := (pass ha hb hu ht hw hp).div ((LH.span_limit hs h).comp hf) hn.ne'
  simpa only [view,id_eq,Function.comp_apply,div_mul_eq_div_div,width] using hh

theorem limit_view (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) (hp : LH.Body P) :
    Tendsto (fun j => view s u v F m Z j P) atTop (𝓝 (response s u v U P)) := by
  rw [response,dif_pos hp]
  have hw : Weight LP.base (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  exact converges hs h ht hw (test_exists P hp).choose_spec.choose_spec

end Planar.OC
