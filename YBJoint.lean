import YBTrace

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

open Dimension ND NP NJ OP OQ QC
variable {K : Set (Space n)} {S H : ℕ → Set (Space n)} {δ : ℕ → ℝ}
  {F : Dir n → ℝ} {u : ℝ} {x : Space n}

/-- All intercepts are allowed. Outside the binary range the difference
of signed masses alone gives a strict lower bound. -/
theorem fit_optimal (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0)
    (ht : 1<t) (h₂ : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω)
    (hc : c∈Ioo (-1:ℝ) 1) (ho : Opt n s t c β) (u : ℝ) (x : Space n) :
    volume.real K*n*price n s c ≤ fitScore s K F u x ∧
      (fitScore s K F u x=volume.real K*n*price n s c ↔
        u=β ∧ QC.cost K F u x=QC.cost K F u 0) := by
  have hp : 0<volume.real K*n := mul_pos h.body.pos (Nat.cast_pos.mpr h.pos)
  by_cases hu : u∈Icc (-1:ℝ) t
  · have h₀ := scaled_fit h hs hm ht h₂ hu
    obtain ⟨hl,he⟩ := even_fit h hs hK hF u x
    have h₁ := mul_le_mul_of_nonneg_left (ho.least.2 ⟨u,hu,rfl⟩) hp.le
    rw [h₀] at hl he
    refine ⟨h₁.trans hl,?_⟩
    constructor
    · intro hh
      have hx := le_antisymm (hh.trans_le h₁) hl
      exact ⟨(ho.eq u hu).mp (mul_left_cancel₀ hp.ne' (hx.symm.trans hh)),he.mp hx⟩
    rintro ⟨hu',hx⟩
    rw [he.mpr hx,(ho.eq u hu).mpr hu']
  have hl := outside_fit h hs hm ht hc hu x
  refine ⟨hl.le,iff_of_false hl.ne' ?_⟩
  rintro ⟨rfl,_⟩
  exact hu ⟨ho.range.1,(ho.range.2.trans (zero_lt_one.trans ht)).le⟩

theorem joint_optimal (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0)
    (ht : 1<t) (h₂ : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω)
    (hc : c∈Ioo (-1:ℝ) 1) (ho : Opt n s t c β) :
    joint s K F=volume.real K*n*price n s c ∧
      volume.real K*n*price n s 0 < joint s K F ∧
      ∀ u x, fitScore s K F u x=joint s K F ↔ u=β ∧ QC.cost K F u x=QC.cost K F u 0 := by
  have hf := fit_optimal h hs hm ht h₂ hK hF hc ho
  have he : joint s K F=volume.real K*n*price n s c := by
    apply IsLeast.csInf_eq
    refine ⟨⟨β,0,((hf β 0).2.mpr ⟨rfl,rfl⟩).symm⟩,?_⟩
    rintro _ ⟨u,x,rfl⟩
    exact (hf u x).1
  refine ⟨he,?_⟩
  rw [he]
  exact ⟨mul_lt_mul_of_pos_left ho.gap (mul_pos h.body.pos (Nat.cast_pos.mpr h.pos)),
    fun u x => (hf u x).2⟩

end Planar.YB
