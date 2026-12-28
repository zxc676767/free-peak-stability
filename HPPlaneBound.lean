import HPPlaneArea

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Form V} {H : V → Ω → ℝ} {α : Ω → ℝ}

def bound (f g h : ℝ) := min f (Real.sqrt (h*g))

theorem bound_pos (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) : 0 < bound f g h :=
  lt_min hf (Real.sqrt_pos.mpr (mul_pos hh hg))

theorem bound_sq (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    bound f g h ^ 2 = min (f^2) (g*h) := by
  have hs := (Real.sq_sqrt (mul_nonneg hh hg)).trans (mul_comm h g)
  unfold bound
  rcases le_total f (Real.sqrt (h*g)) with h'|h'
  · rw [min_eq_left h',min_eq_left ((pow_le_pow_left₀ hf h' 2).trans_eq hs)]
  rw [min_eq_right h',min_eq_right (hs.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2)),hs]

namespace Surface
variable (S : Surface A K P H μ α c f g h)
include S

theorem tangent_P : A.B (P-f • K) K = 0 := by simp [S.mixed,S.unit]

theorem spread : -A.B (P-f • K) (P-f • K) = f^2 - A.B P P := by
  rw [A.quad,S.mixed,S.unit]; ring

theorem spread_bound (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    -A.B (P-f • K) (P-f • K) ≤ bound f g h ^ 2 := by
  rw [S.spread,bound_sq hf hg hh,le_min_iff]
  constructor <;> linarith only [S.area_nn,S.area_bound]

theorem spread_eq (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    -A.B (P-f • K) (P-f • K) = bound f g h ^ 2 ↔
    (f^2 ≤ g*h → A.B P P = 0) ∧
    (g*h ≤ f^2 → residual H K P α c f g h =ᵐ[μ] 0) := by
  rw [S.spread,bound_sq hf hg hh,← S.area_eq]
  constructor
  · intro he
    constructor
    · intro hb
      rw [min_eq_left hb] at he
      linarith only [he]
    intro hb
    rw [min_eq_right hb] at he
    linarith only [he]
  rintro ⟨h₁,h₂⟩
  rcases le_total (f^2) (g*h) with he|he
  · rw [min_eq_left he,h₁ he,sub_zero]
  rw [min_eq_right he,h₂ he]
  ring

theorem score (hu : A.B U K = 0) :
    (∫ ω, H U ω * α ω ∂μ) = 2*(-A.B U (P-f • K)) := by
  rw [S.dual,map_sub,map_smul,smul_eq_mul,hu];ring

theorem sharp_cs (hu : A.B U K = 0) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    (∫ ω, H U ω * α ω ∂μ) ≤ 2*Real.sqrt (-A.B U U) * bound f g h := by
  have hx := A.cs S.unit hu S.tangent_P
  have hy := A.tangent S.unit hu
  have he := mul_le_mul_of_nonneg_left (S.spread_bound hf.le hg.le hh.le) (neg_nonneg.mpr hy)
  have hw := Real.sq_sqrt (neg_nonneg.mpr hy)
  have hz : -A.B U (P-f • K) ≤ Real.sqrt (-A.B U U) * bound f g h := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (bound_pos hf hg hh).le)
    rw [neg_sq,mul_pow,hw]
    linarith only [hx,he]
  rw [S.score hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

/-- Equality in the final mixed-area estimate. The middle two
conditions both apply if the two branches agree. -/
theorem sharp (hu : A.B U K = 0) (he : -A.B U U ≤ 1)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    (∫ ω, H U ω * α ω ∂μ) ≤ 2*bound f g h ∧
    ((∫ ω, H U ω * α ω ∂μ) = 2*bound f g h ↔
      -A.B U U = 1 ∧
      ((f^2 ≤ g*h → A.B P P=0) ∧
       (g*h ≤ f^2 → residual H K P α c f g h =ᵐ[μ] 0)) ∧
      A.Radical ((P-f • K)-bound f g h • U)) := by
  obtain ⟨hl,hr⟩ := A.tilt S.unit hu S.tangent_P (bound_pos hf hg hh) he
    (S.spread_bound hf.le hg.le hh.le)
  rw [S.spread_eq hf.le hg.le hh.le] at hr
  rw [S.score hu,← hr]
  refine ⟨by linarith only [hl],?_⟩
  constructor <;> intro h' <;> linarith only [h']

end Surface

end Planar.HP
