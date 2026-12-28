import JDFormulas
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Product
namespace Fields
variable (A : Fields σ τ E)

/-- HPEquality Proposition 3.1. The maximum is attained. Both sides use
the explicit integrals of the paper, including the free translation. -/
theorem duality (p : C(E,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest {x | ∃ (l : Test (P × Y)) (a : ℝ), A.valid l a ∧
      (∫ t, alpha l τ t*A.U t ∂σ)-A.ψ l a p δ/A.r = x} (sInf (A.primal p δ)) := by
  rw [← A.primal_eq]
  obtain ⟨l,a,hl,he⟩ := A.data.strong p δ hδ
  refine ⟨⟨l,a,(A.valid_iff l a).mp hl,?_⟩,?_⟩
  · rw [← A.trace_eq,← A.slack_eq]
    exact he
  · rintro _ ⟨l',a',hl',rfl⟩
    rw [← A.trace_eq,← A.slack_eq]
    exact A.data.weak p δ l' a' hδ ((A.valid_iff l' a').mpr hl')

variable (p : ℕ → C(E,ℝ)) (δ : ℕ → ℝ) (K : Set (Lp ℝ 1 σ)) (C en : ℝ)


def limitingCosts := {x | ∃ z b, b ∈ K ∧ A.J z b = x}

def Tests := ∃ (l : ℕ → Test (P × Y)) (a : ℕ → ℝ),
  (∀ j, A.valid (l j) (a j)) ∧
  Tendsto (fun j => ∫ x, alpha (l j) τ x * A.U x ∂σ) atTop (𝓝 (2*C/A.r)) ∧
  Tendsto (fun j => A.ψ (l j) (a j) (p j) (δ j)) atTop (𝓝 0)

theorem tests_iff : A.Tests p δ C ↔ A.data.Equality p δ (2*C/A.r) := by
  simp only [Tests,Data.Equality,A.trace_eq,A.valid_iff,A.slack_eq]

/-- The remaining compactness, mixed-volume and body-realization inputs
from HC and HP. No duality or equality is postulated. -/
structure Inputs : Prop where
  pos : 0 < C
  scales : ∀ j, 0 < δ j
  energy : en ∈ Icc (0:ℝ) 1
  zero : 0 ∈ K
  cone : ∀ b ∈ K, ∀ c : ℝ, 0 ≤ c → c • b ∈ K
  estimate : sInf (A.limitingCosts K) ≤ (2*C/A.r)*Real.sqrt en
  recovery : ∀ b ∈ K, ∃ F : ℕ → C(E,ℝ), (∀ᶠ j in atTop, Feasible A.e (F j)) ∧
    Tendsto (fun j => A.field (p j) (δ j) (F j)) atTop (𝓝 b)

/-- Reduction to the primal cost, HPEquality Lemma 2.1.
Here d j denotes Dfree(fⱼ)/δⱼ. -/
def Reduction (d : ℕ → ℝ) := Tendsto
  (fun j => d j - (A.r/2)*sInf (A.primal (p j) (δ j))) atTop (𝓝 0)

namespace Inputs
variable {A : Fields σ τ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ}
  {K : Set (Lp ℝ 1 σ)} {C en : ℝ}

variable (H : A.Inputs p δ K C en)
include H

theorem geometry : A.data.Geometry p δ (2*C/A.r) en := by
  refine ⟨div_pos (mul_pos (by norm_num) H.pos) A.hr,H.energy,H.scales,?_⟩
  intro b hb
  have hi : IsGLB (A.limitingCosts K) (sInf (A.limitingCosts K)) := by
    refine isGLB_csInf ⟨_,0,0,H.zero,rfl⟩ ⟨0,?_⟩
    rintro _ ⟨z,u,_,rfl⟩
    rw [← A.cost_eq]
    exact norm_nonneg _
  obtain ⟨_,⟨z,u,hu,rfl⟩,_,h⟩ := hi.exists_between (lt_of_le_of_lt H.estimate hb)
  refine ⟨A.candidate z u,(A.cost_eq z u).trans_lt h,fun c hc => ?_⟩
  obtain ⟨F,hF,hconv⟩ := H.recovery _ (H.cone u hu c hc)
  refine ⟨fun j => A.candidate (c • z) (A.field (p j) (δ j) (F j)),?_,?_⟩
  · filter_upwards [hF] with j hj
    exact ⟨_,_,hj,A.shift _ _ _ _⟩
  · have hL := (A.B.continuous.tendsto _).comp hconv
    have he : A.candidate (c • z) (c • u) = c • A.candidate z u := by
      simp only [candidate,map_smul,smul_add]
    rw [← he]
    exact tendsto_const_nhds.add hL

theorem sharp_upper {d : ℕ → ℝ} (h : A.Reduction p δ d) {b : ℝ} (hb : C < b) :
    ∀ᶠ j in atTop, d j < b := by
  let a := (b+C)/2
  have ha : 2*C/A.r < 2*a/A.r :=
    (div_lt_div_iff_of_pos_right A.hr).mpr (by unfold a; linarith)
  have hb' : 0 < b-a := by unfold a; linarith
  unfold Reduction at h
  filter_upwards [H.geometry.coarse ha,h.eventually (gt_mem_nhds hb')] with j hj h'
  change d j - A.r/2*sInf (A.primal (p j) (δ j)) < b-a at h'
  rw [← A.primal_eq] at h'
  change d j - A.r/2*A.data.I (p j) (δ j) < b-a at h'
  have h'' := (lt_div_iff₀ A.hr).mp hj
  linarith

/-- HPEquality Theorem 1.1 on an extracted sequence. -/
theorem test_iff {d : ℕ → ℝ} (h : A.Reduction p δ d) :
    Tendsto d atTop (𝓝 C) ↔ A.Tests p δ C := by
  rw [A.tests_iff,← H.geometry.exact_iff]
  unfold Reduction at h
  simp only [← A.primal_eq] at h
  have hr := A.hr
  constructor
  · intro hd
    have ht := ((hd.sub h).const_mul 2).div_const A.r
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    unfold Data.I
    field_simp
  · intro hi
    have ht := h.add (hi.const_mul (A.r/2))
    rw [zero_add,show A.r/2*(2*C/A.r) = C by field_simp; ring] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    exact sub_add_cancel _ _

theorem full_energy {d : ℕ → ℝ} (h : A.Reduction p δ d)
    (hd : Tendsto d atTop (𝓝 C)) : en = 1 :=
  H.geometry.energy_full
    (H.geometry.exact_iff.mpr ((A.tests_iff p δ C).mp ((H.test_iff h).mp hd)))

end Inputs
end Fields
end Product
end Planar.JD

