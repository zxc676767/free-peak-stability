import IIRSmooth
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable [Nontrivial (Space n)]
variable (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hp : p∈K) (hZ : Tendsto Z atTop (𝓝 p)) (hf : MemLp F 2 (σ n))
    (hF : ICX.Factored K F)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n) atTop (𝓝 0))
include hn hk hi hs hS hd ht hp hZ hf hF hv

theorem factored (ha : Integrable A (σ n)) (hA : ICX.Factored K A)
    (hb : Integrable B (σ n)) (hB : ICX.Factored K B)
    (hsign : ∀ᵐ ω ∂(σ n).restrict (ICW.supportMask K p), 0 ≤ A ω)
    (hnB : ∀ᵐ ω ∂σ n, B ω ≤ 0) :
    Possible K S d Z (fun ω => F ω + (A ω + IBF.xi K p ω * B ω)) := by
  obtain ⟨M,hM,hm⟩ := bounded hk hi
  have hn' : 0<(n:ℝ) := by positivity
  have h₁ := hf.integrable (by norm_num)
  have h₂ := ICX.combine_int hk hi hp ha hb
  refine close hn hk hi hs hS (h₁.add h₂) ?_
  intro e he
  obtain ⟨D,E,hc,he',hl,he'',hd',he₁,hq⟩ := ICX.approx_pair hk hi hp ha hA hb hB hsign hnB
    (div_pos he (mul_pos hn' hM))
  let err (ω : Dir n) := |(A ω + IBF.xi K p ω * B ω) -
      (D (nu K 0 ω) + IBF.xi K p ω * E (nu K 0 ω))|
  have herr : Integrable err (σ n) :=
    (h₂.sub (ICX.combine_int hk hi hp hd' he₁)).abs
  have hg := smooth hn hk hi hs hS hd ht hp hZ hf hF hv hc hl he' he''
  refine ⟨_,_,((hf.add (field_square hk hi hc)).add
    (IBG.edge_square hk hi hp he')).integrable (by norm_num),herr.const_mul ((n:ℝ)*M),?_,?_,hg⟩
  · intro ω
    have hpow : 0<power K ω := pow_pos (ray hk hi (dir_nz ω)).1 _
    simp only [Pi.add_apply,IBG.edge,field,add_assoc,add_sub_add_left_eq_sub,err,
      abs_mul,abs_of_pos (mul_pos hn' hpow),abs_of_pos hn',abs_of_pos hpow]
    rw [mul_comm (E (nu K 0 ω))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm ω) hn'.le) (abs_nonneg _)
  · rw [integral_const_mul,mul_comm]
    exact (lt_div_iff₀ (mul_pos hn' hM)).mp hq

end Planar.IIR