import JDSupport
import JDRepresent
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product-space data. e = -p₀, U is the lifted trace, S is the map
z ↦ z·ν, W = B(U/v), Q f = B(D f(ω)), where B b = X b + η(b)h.
Thus all maps take values in the same real L¹ space. -/
structure Data (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  r : ℝ
  pos : 0 < r
  e : E
  ne : e ≠ 0
  U : Lp ℝ 1 μ
  S : E →ₗ[ℝ] Lp ℝ 1 μ
  W : Lp ℝ 1 μ
  Q : C(E,ℝ) →ₗ[ℝ] Lp ℝ 1 μ

namespace Data
variable (D : Data μ E) (p : C(E,ℝ)) (δ : ℝ) (l : Test Ω) (a : ℝ)

def shift (z : E) (f : C(E,ℝ)) : Lp ℝ 1 μ :=
  D.S z + D.W + δ⁻¹ • (D.Q p - D.Q f)

def comparisons : Set (Lp ℝ 1 μ) :=
  {v | ∃ z f, Feasible D.e f ∧ D.shift p δ z f = v}

def costs : Set ℝ := {x | ∃ v ∈ D.comparisons p δ, ‖D.U-v‖ = x}

def I := sInf (D.costs p δ)

theorem infimum : IsGLB (D.costs p δ) (D.I p δ) := by
  refine isGLB_csInf ⟨_,_,⟨0,0,zero_feasible _,rfl⟩,rfl⟩ ⟨0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact norm_nonneg _

theorem le_cost {v : Lp ℝ 1 μ} (hv : v ∈ D.comparisons p δ) :
    D.I p δ ≤ ‖D.U-v‖ := (D.infimum p δ).1 ⟨v,hv,rfl⟩

theorem nn : 0 ≤ D.I p δ := by
  apply (D.infimum p δ).2
  rintro _ ⟨_,_,rfl⟩
  exact norm_nonneg _

theorem convex_residuals : Convex ℝ {w | ∃ v ∈ D.comparisons p δ, D.U-v=w} := by
  rintro _ ⟨_,⟨z,f,hf,rfl⟩,rfl⟩ _ ⟨_,⟨w,g,hg,rfl⟩,rfl⟩ a b ha hb hab
  refine ⟨_,⟨a • z+b • w,_,hf.mix hg ha hb hab,rfl⟩,?_⟩
  simp only [shift,map_add,map_smul]
  rw [show b = 1-a by linarith]
  module

def pairing : C(E,ℝ) →ₗ[ℝ] ℝ :=
  D.r • ((l.eval μ).toLinearMap.comp D.Q)

theorem pairing_apply (f : C(E,ℝ)) :
    D.pairing l f = D.r*l.eval μ (D.Q f) := rfl

def Valid := (∀ z, l.eval μ (D.S z) = 0) ∧ Polar D.e (D.pairing l) a

def slack := D.r*l.eval μ D.W + (D.pairing l p + a)/δ

def score := l.eval μ D.U - D.slack p δ l a / D.r

theorem slack_max (hd : 0 < δ) (h : D.Valid l a) :
    IsGreatest {x | ∃ v ∈ D.comparisons p δ, D.r*l.eval μ v = x} (D.slack p δ l a) := by
  obtain ⟨⟨f,hf,eq⟩,hmax⟩ := h.2.maximum D.ne
  have key (z : E) (g : C(E,ℝ)) : D.r*l.eval μ (D.shift p δ z g) =
      D.r*l.eval μ D.W + (D.pairing l p + -D.pairing l g)/δ := by
    simp only [shift,map_add,map_smul,map_sub,h.1,smul_eq_mul,pairing_apply]
    ring
  refine ⟨⟨_,⟨0,f,hf,rfl⟩,by rw [key,eq]; rfl⟩,?_⟩
  rintro _ ⟨_,⟨z,g,hg,rfl⟩,rfl⟩
  rw [key]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (hmax ⟨g,hg,rfl⟩)) hd.le)

theorem weak (hd : 0 < δ) (h : D.Valid l a) : D.score p δ l a ≤ D.I p δ := by
  apply (D.infimum p δ).2
  rintro _ ⟨v,hv,rfl⟩
  have hm := (D.slack_max p δ l a hd h).2 ⟨v,hv,rfl⟩
  have hle : l.eval μ v ≤ D.slack p δ l a / D.r :=
    (le_div_iff₀ D.pos).mpr (by rw [mul_comm]; exact hm)
  refine (sub_le_sub_left hle _).trans ?_
  rw [← map_sub]
  exact l.le _

theorem necessary (hd : 0 < δ)
    (h : ∀ v ∈ D.comparisons p δ, D.I p δ ≤ l.eval μ (D.U-v)) :
    ∃ a, D.Valid l a ∧ D.score p δ l a = D.I p δ := by
  let b := l.eval μ D.U - D.I p δ - l.eval μ D.W - δ⁻¹*l.eval μ (D.Q p)
  have bound (z : E) (f : C(E,ℝ)) (hf : Feasible D.e f) :
      l.eval μ (D.S z) - δ⁻¹*l.eval μ (D.Q f) ≤ b := by
    have hp := h _ ⟨z,f,hf,rfl⟩
    simp only [shift,map_sub,map_add,map_smul,smul_eq_mul] at hp
    dsimp [b]
    linarith
  have zero (z : E) : 0 ≤ l.eval μ (D.S z) := by
    apply ray (v:=-b)
    intro c hc
    have ht := bound ((-c) • z) _ (zero_feasible _)
    simp only [map_zero,map_smul,smul_eq_mul,mul_zero,sub_zero] at ht
    linarith
  have hz (z : E) : l.eval μ (D.S z) = 0 := by
    have ht := zero (-z)
    rw [map_neg,map_neg] at ht
    exact le_antisymm (neg_nonneg.mp ht) (zero z)
  obtain ⟨a,ha⟩ : ∃ a, Polar D.e (D.pairing l) a := by
    apply polar_of_bound D.ne (m:=D.r*((-b)*δ))
    intro f hf
    rw [pairing_apply]
    apply mul_le_mul_of_nonneg_left _ D.pos.le
    rw [← le_div_iff₀ hd,div_eq_inv_mul]
    have ht := bound 0 f hf
    rw [hz] at ht
    linarith
  have had : D.Valid l a := ⟨hz,ha⟩
  refine ⟨a,had,le_antisymm (D.weak p δ l a hd had) ?_⟩
  obtain ⟨v,hv,eq⟩ := (D.slack_max p δ l a hd had).1
  unfold score
  rw [← eq,mul_div_cancel_left₀ _ D.pos.ne',← map_sub]
  exact h v hv

/-- HPEquality, Proposition 3.1, strengthened to actual dual attainment. -/
theorem strong [IsFiniteMeasure μ] (hd : 0 < δ) :
    ∃ l a, D.Valid l a ∧ D.score p δ l a = D.I p δ := by
  obtain ⟨l,hl⟩ := separate_L1 (D.convex_residuals p δ) (d:=D.I p δ)
    (by rintro _ ⟨v,hv,rfl⟩; exact D.le_cost p δ hv)
  exact ⟨l,D.necessary p δ l hd (fun v hv => hl _ ⟨v,hv,rfl⟩)⟩

end Data
end Planar.JD

