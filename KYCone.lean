import KYVarying
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


/-- A norming L¹ functional has the sign of its argument away from
the zero set. No pointwise condition is forced on the zero set. -/
theorem norming_iff (l : Test Ω) (u : Lp ℝ 1 μ) :
    l.eval μ u = ‖u‖ ↔ ∀ᵐ x ∂μ, l.f x * u x = |u x| := by
  rw [Test.eval_eq,L1.norm_eq_integral_norm]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h
    have hp : 0 ≤ᵐ[μ] (fun x => |u x| - l.f x * u x) := by
      refine Eventually.of_forall fun x => sub_nonneg.mpr ?_
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (l.bd x))
    have hi := (L1.integrable_coeFn u).abs
    have h' := (integral_eq_zero_iff_of_nonneg_ae hp (hi.sub (l.prod_int u))).mp
      (by rw [integral_sub hi (l.prod_int u),h,sub_self])
    filter_upwards [h'] with x hx
    exact (sub_eq_zero.mp hx).symm
  · exact integral_congr_ae

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A : Fields σ τ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ}
  {K : Set (Lp ℝ 1 σ)} {C en : ℝ} {l : Test (P × Y)} {a : ℝ}


/-- Polar constraints corresponding to all free translations and the
limiting cone of first-order shape changes. -/
structure LimitPolar (A : Fields σ τ E) (K : Set (Lp ℝ 1 σ)) (l : Test (P × Y)) : Prop where
  translation : ∀ z, l.eval (σ.prod τ) (A.data.S z) = 0
  sign : ∀ b ∈ K, l.eval (σ.prod τ) (A.B b) ≤ 0

theorem LimitPolar.integral (h : LimitPolar A K l) (b : Lp ℝ 1 σ) (hb : b ∈ K) :
    (∫ x, (A.g l x-A.c l)*b x ∂σ) ≤ 0 := by
  rw [← A.B_pair]
  exact mul_nonpos_of_nonneg_of_nonpos A.hr.le (h.sign b hb)

theorem LimitPolar.split (h : LimitPolar A K l) (z : E) (b : Lp ℝ 1 σ) :
    l.eval (σ.prod τ) (A.data.U-A.candidate z b) =
      l.eval (σ.prod τ) A.data.U - l.eval (σ.prod τ) (A.B b) := by
  have he : A.candidate z b = A.data.S z + A.B b := rfl
  rw [map_sub,he,map_add,h.translation,zero_add]

theorem LimitPolar.weak (h : LimitPolar A K l) (z : E) {b : Lp ℝ 1 σ} (hb : b ∈ K) :
    l.eval (σ.prod τ) A.data.U ≤ A.J z b := by
  rw [← A.cost_eq]
  refine le_trans ?_ (l.le _)
  rw [h.split]
  exact (le_sub_self_iff _).mpr (h.sign b hb)

theorem LimitPolar.sharp_iff (h : LimitPolar A K l) (z : E) {b : Lp ℝ 1 σ} (hb : b ∈ K) :
    A.J z b = (∫ x, alpha l τ x * A.U x ∂σ) ↔
      (∫ x, (A.g l x-A.c l)*b x ∂σ) = 0 ∧
      ∀ᵐ x ∂σ.prod τ, l.f x * (A.data.U-A.candidate z b) x = |(A.data.U-A.candidate z b) x| := by
  rw [← A.B_pair,← A.trace_eq,← norming_iff,← A.cost_eq,h.split]
  have ht := l.le (A.data.U-A.candidate z b)
  rw [h.split] at ht
  rw [mul_eq_zero,or_iff_right A.hr.ne']
  constructor
  · intro he
    constructor <;> linarith only [ht,h.sign b hb,he]
  · rintro ⟨e,f⟩
    linarith only [e,f]

theorem infimum (A : Fields σ τ E) (h₀ : (0 : Lp ℝ 1 σ) ∈ K) :
    IsGLB (A.limitingCosts K) (sInf (A.limitingCosts K)) := by
  refine isGLB_csInf ⟨_,0,0,h₀,rfl⟩ ⟨0,?_⟩
  rintro _ ⟨z,b,_,rfl⟩
  rw [← A.cost_eq]
  exact norm_nonneg _

theorem LimitPolar.lower (h : LimitPolar A K l) (h₀ : 0 ∈ K) :
    l.eval (σ.prod τ) A.data.U ≤ sInf (A.limitingCosts K) := by
  apply (infimum A h₀).2
  rintro _ ⟨z,b,hb,rfl⟩
  exact h.weak z hb

theorem cone_duality (A : Fields σ τ E) (h₀ : 0 ∈ K) (hc : Convex ℝ K)
    (hr : ∀ b ∈ K, ∀ c : ℝ, 0 ≤ c → c • b ∈ K) :
    IsGreatest {r | ∃ l, LimitPolar A K l ∧
      (∫ x, alpha l τ x * A.U x ∂σ) = r} (sInf (A.limitingCosts K)) := by
  let S : Set (Lp ℝ 1 (σ.prod τ)) :=
    {u | ∃ z b, b ∈ K ∧ A.data.U-A.candidate z b = u}
  have hconv : Convex ℝ S := by
    rintro _ ⟨z,b,hb,rfl⟩ _ ⟨w,d,hd,rfl⟩ c v h₁ h₂ h
    refine ⟨c • z+v • w,_,hc hb hd h₁ h₂ h,?_⟩
    simp only [Fields.candidate,map_add,map_smul]
    rw [show v=1-c by linarith]
    module
  let m := sInf (A.limitingCosts K)
  obtain ⟨l,hl⟩ := separate_L1 hconv (d:=m) (by
    rintro _ ⟨z,b,hb,rfl⟩
    rw [A.cost_eq]
    exact (infimum A h₀).1 ⟨z,b,hb,rfl⟩)
  have hbound (z : E) (b : Lp ℝ 1 σ) (hb : b ∈ K) :
      l.eval (σ.prod τ) (A.candidate z b) ≤ 0 := by
    have hle : 0 ≤ -l.eval (σ.prod τ) (A.candidate z b) := by
      apply ray (v:=m-l.eval (σ.prod τ) A.data.U)
      intro c hpos
      have h := hl _ ⟨c • z,_,hr b hb c hpos,rfl⟩
      have e : A.candidate (c • z) (c • b) = c • A.candidate z b := by
        simp only [Fields.candidate,map_smul,smul_add]
      rw [e,map_sub,map_smul,smul_eq_mul] at h
      linarith only [h]
    exact neg_nonneg.mp hle
  have ht (z : E) : l.eval (σ.prod τ) (A.data.S z) ≤ 0 := by
    have h := hbound z 0 h₀
    rw [Fields.candidate,map_zero,add_zero] at h
    exact h
  have hp : LimitPolar A K l := by
    constructor
    · intro z
      have h := ht (-z)
      rw [map_neg,map_neg] at h
      exact le_antisymm (ht z) (neg_nonpos.mp h)
    · intro b hb
      simpa only [Fields.candidate,map_zero,zero_add] using hbound 0 b hb
  refine ⟨⟨l,hp,?_⟩,?_⟩
  · rw [← A.trace_eq]
    refine le_antisymm (hp.lower h₀) ?_
    have h := hl _ ⟨0,0,h₀,rfl⟩
    simpa only [Fields.candidate,map_zero,zero_add,sub_zero] using h
  · rintro _ ⟨l',hl',rfl⟩
    rw [← A.trace_eq]
    exact hl'.lower h₀

end Planar.KY

