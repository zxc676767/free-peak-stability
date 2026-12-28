import PCUniform
import PCCaps
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NI NN

theorem gap_identity (h w z : ℝ) (hτ : 0<τ) (hr : 0<r) (hs : 0<s)
    (hc : 0<1/r-1/s) :
    (a*h+τ*w-z)/r-(b*h+τ*w-z)/s =
      τ*(1/r-1/s)*(w-((b/s-a/r)/(τ*(1/r-1/s))*h+τ⁻¹*z)) := by
  have hp := mul_pos hτ hc
  rw [mul_sub,mul_add,←mul_assoc (τ*(1/r-1/s)) _ h,
    mul_div_cancel₀ _ hp.ne']
  field_simp
  ring

theorem witness_gap
    (hw : ∀ (a : ℝ) (z : Space n), ∃ i, e≤|w i-(a*h i+L i z)|)
    (he : 0<e) (hr : 0<r) (hs : 0<s) (hτ : 0<τ)
    (hc : 0<c) (hc' : c≤1/r-1/s) (a b : ℝ) (z : Space n) :
    ∃ i, τ*(c*e) ≤ |(a*h i+τ*w i-L i z)/r-(b*h i+τ*w i-L i z)/s| := by
  obtain ⟨i,hi⟩ := hw ((b/s-a/r)/(τ*(1/r-1/s))) (τ⁻¹ • z)
  rw [map_smul,smul_eq_mul] at hi
  have hq := hc.trans_le hc'
  refine ⟨i,?_⟩
  rw [gap_identity _ _ _ hτ hr hs hq,abs_mul,abs_of_pos (mul_pos hτ hq),←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc' hτ.le) hi he.le (mul_pos hτ hq).le

variable [Fintype ι] {P : ι → Dual (m+1)} {u₀ : Space (m+1)}
  {X Y : Set (Space (m+1))}

theorem normalized_gap (hX : PR.Solid X) (hY : PR.Solid Y) (he : X=cell P h)
    (hp : ∀ j, P j u₀<h j) (hi : ∀ i, Facet P h i)
    (hI : Independent P h (fun i => supVal Y (P i)))
    (hl : 0<l) (hR : 0<R) (hc : 0<c) :
    ∃ d>0, ∀ᶠ τ in 𝓝[>] (0:ℝ),
      ∀ a b : ℝ, 0<a → 0<b →
      let U := a • X+τ • Y
      let V := b • X+τ • Y
      a/volRadius U∈Icc l R → b/volRadius V∈Icc l R →
      c≤1/volRadius U-1/volRadius V →
      ∀ z : Space (m+1), τ*d≤delta (chart U z) (chart V z) := by
  obtain ⟨e,he',hw⟩ := hI.quantitative
  have hk : IsCompact (cell P h) := he ▸ hX.compact
  obtain ⟨d,hd,hu⟩ := uniform_face hk hp hi hl hR (mul_pos hc he')
  refine ⟨d,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu] with τ hτ hj a b ha hb
  have hτ' : 0<τ := hτ
  have h₁ := ON.solid_mix hX hY a hτ'
  have h₂ := ON.solid_mix hX hY b hτ'
  intro U V ha' hb' hgap z
  exact hj _ _ _ _ (chart_compact h₁ z) (chart_compact h₂ z)
    (fun i => cap he hX hY ha hτ' z i rfl ha'.1 ha'.2)
    (fun i => cap he hX hY hb hτ' z i rfl hb'.1 hb'.2)
    (witness_gap hw he' (vol_pos h₁) (vol_pos h₂) hτ' hc hgap a b z)

end Planar.PC