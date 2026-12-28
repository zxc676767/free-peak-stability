import KYCone
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A : Fields σ τ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ}
  {K : Set (Lp ℝ 1 σ)} {C en : ℝ} {l : Test (P × Y)} {a : ℝ}


theorem WeakStar.polar {L : ℕ → Test (P × Y)} {x : ℕ → ℝ}
    (hw : WeakStar (σ.prod τ) L l)
    (hv : ∀ j, A.data.Valid (L j) (x j))
    (hd : ∀ j, 0 < δ j)
    (hs : Tendsto (fun j => A.data.slack (p j) (δ j) (L j) (x j)) atTop (𝓝 0))
    (hr : ∀ b ∈ K, ∃ F : ℕ → C(E,ℝ), (∀ᶠ j in atTop, Feasible A.e (F j)) ∧
      Tendsto (fun j => A.field (p j) (δ j) (F j)) atTop (𝓝 b)) :
    LimitPolar A K l := by
  constructor
  · intro z
    refine tendsto_nhds_unique (hw (A.data.S z)) ?_
    simp only [(hv _).1 z,tendsto_const_nhds]
  · intro b hb
    obtain ⟨F,hF,hconv⟩ := hr b hb
    have ht := (A.B.continuous.tendsto _).comp hconv
    apply nonpos_of_mul_nonpos_right _ A.hr
    refine le_of_tendsto_of_tendsto ((hw.moving ht).const_mul A.r) hs ?_
    filter_upwards [hF] with j hj
    have he : A.data.shift (p j) (δ j) 0 (F j) =
        A.B (A.field (p j) (δ j) (F j)) := by
      rw [A.shift,Fields.candidate,map_zero,map_zero,zero_add]
    exact (A.data.slack_max _ _ _ _ (hd j) (hv j)).2 ⟨_,⟨_,_,hj,he⟩,rfl⟩

/-- A limiting polar certificate for asymptotic equality. It contains
both the original support inequalities and the sign of the dual pairing
on every member of the limiting comparison cone. -/
structure Certificate (A : Fields σ τ E) (K : Set (Lp ℝ 1 σ)) (C : ℝ)
    (l : Test (P × Y)) (a : ℝ) : Prop where
  valid : A.valid l a
  polar : LimitPolar A K l
  exact_trace : (∫ x, alpha l τ x*A.U x ∂σ) = 2*C/A.r

theorem Certificate.optimal (h : Certificate A K C l a) (H : A.Inputs p δ K C en) :
    sInf (A.limitingCosts K) = 2*C/A.r := by
  have hi := h.polar.lower H.zero
  rw [A.trace_eq,h.exact_trace] at hi
  have hp : 0 < 2*C/A.r := div_pos (mul_pos (by norm_num) H.pos) A.hr
  exact le_antisymm (H.estimate.trans (mul_le_of_le_one_right hp.le
    (Real.sqrt_le_one.mpr H.energy.2))) hi

theorem Certificate.full (h : Certificate A K C l a) (H : A.Inputs p δ K C en) :
    en = 1 := by
  have hle := H.estimate
  rw [h.optimal H] at hle
  have hp : 0 < 2*C/A.r := div_pos (mul_pos (by norm_num) H.pos) A.hr
  exact le_antisymm H.energy.2 (le_of_not_gt fun he =>
    not_lt_of_ge hle (mul_lt_of_lt_one_right hp (show Real.sqrt en < 1 by
      simpa using Real.sqrt_lt_sqrt H.energy.1 he)))

theorem Certificate.minimizer_iff (h : Certificate A K C l a) (H : A.Inputs p δ K C en)
    (z : E) {b : Lp ℝ 1 σ} (hb : b ∈ K) :
    A.J z b = sInf (A.limitingCosts K) ↔
      (∫ x, (A.g l x-A.c l)*b x ∂σ) = 0 ∧
      ∀ᵐ x ∂σ.prod τ, l.f x * (A.data.U-A.candidate z b) x = |(A.data.U-A.candidate z b) x| := by
  rw [h.optimal H,← h.exact_trace]
  exact h.polar.sharp_iff z hb

/-- Simultaneous weak-star compactness for an arbitrary sequence of
tests in HPEquality Theorem 1.1. All unscaled support constraints pass
to the limit without diagonalizing over convex bodies. -/
theorem certificate_extract [IsSeparable (σ.prod τ)] (H : A.Inputs p δ K C en)
    {L : ℕ → Test (P × Y)} {x : ℕ → ℝ}
    (hv : ∀ j, A.valid (L j) (x j))
    (ht : Tendsto (fun j => ∫ y, alpha (L j) τ y * A.U y ∂σ) atTop (𝓝 (2*C/A.r)))
    (hs : Tendsto (fun j => A.ψ (L j) (x j) (p j) (δ j)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (l : Test (P × Y)) (a : ℝ), StrictMono φ ∧
      WeakStar (σ.prod τ) (L ∘ φ) l ∧ Tendsto (x ∘ φ) atTop (𝓝 a) ∧
      Certificate A K C l a ∧
      ∀ q, Tendsto δ atTop (𝓝 0) →
        Tendsto (fun j => A.data.Q (p j)) atTop (𝓝 (A.data.Q q)) →
        (∫ y, (A.g l y-A.c l)*(A.D y*q (A.ω y)) ∂σ)+a = 0 := by
  have hv' (j) := (A.valid_iff _ _).mpr (hv j)
  obtain ⟨φ,l,a,hφ,hw,ha,hv''⟩ :=
    polar_extract (fixed A.data) (L:=L) (a:=x) (Eventually.of_forall hv')
  have hφ' := hφ.tendsto_atTop
  simp only [← A.slack_eq] at hs
  refine ⟨φ,l,a,hφ,hw,ha,⟨(A.valid_iff _ _).mp hv'',?_,?_⟩,?_⟩
  · refine hw.polar (x:=x ∘ φ) (δ:=δ ∘ φ) (p:=p ∘ φ)
      (fun j => hv' (φ j)) (fun j => H.scales _) (hs.comp hφ') ?_
    intro b hb
    obtain ⟨F,hF,hconv⟩ := H.recovery b hb
    exact ⟨F ∘ φ,hφ'.eventually hF,hconv.comp hφ'⟩
  · simp only [← A.trace_eq] at ht
    rw [← A.trace_eq]
    exact tendsto_nhds_unique (hw A.data.U) (ht.comp hφ')
  · intro q hd hp
    rw [← A.pair_eq]
    exact hw.contact ha (p:=p ∘ φ) (hp.comp hφ') (hd.comp hφ')
      (fun j => H.scales _) (hs.comp hφ')

theorem equality_certificate [IsSeparable (σ.prod τ)] (H : A.Inputs p δ K C en)
    {d : ℕ → ℝ} (h : A.Reduction p δ d) (hd : Tendsto d atTop (𝓝 C)) :
    ∃ (l : Test (P × Y)) (a : ℝ), Certificate A K C l a ∧
      en = 1 ∧ sInf (A.limitingCosts K) = 2*C/A.r ∧
      ∀ q, Tendsto δ atTop (𝓝 0) →
        Tendsto (fun j => A.data.Q (p j)) atTop (𝓝 (A.data.Q q)) →
        (∫ y, (A.g l y-A.c l)*(A.D y*q (A.ω y)) ∂σ)+a = 0 := by
  obtain ⟨L,x,hv,ht,hs⟩ := (H.test_iff h).mp hd
  obtain ⟨_,l,a,_,_,_,hc,hq⟩ := certificate_extract H hv ht hs
  exact ⟨l,a,hc,hc.full H,hc.optimal H,hq⟩

end Planar.KY

