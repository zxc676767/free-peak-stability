import PCTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OP OQ
variable {S H J : ℕ → Set (Space n)} {d k q₀ : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {x : Space n} {α β : ℝ}

theorem unilateral [Nontrivial (Space n)]
    (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S) (hv : ∀ j, PR.Solid (H j))
    (hf : Good 2 F) (ht : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F)
      atTop (𝓝 0)) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hκ : ∀ j, 0<k j) (hκ' : Tendsto k atTop (𝓝 1))
    (hδ : Tendsto (fun j => delta (S j) (shell (H j) (Z j) (k j))/d j) atTop (𝓝 0))
    (hq : ∀ j, 0<q₀ j)
    (hα : Tendsto (fun j => d j/q₀ j) atTop (𝓝 α))
    (hβ : Tendsto (fun j => (1-k j)/q₀ j) atTop (𝓝 β))
    (hz : Tendsto (fun j => (q₀ j)⁻¹ • Z j) atTop (𝓝 x)) :
    ∀ᵐ ω ∂σ n, α*F ω+β-nu K 0 ω x≤0 := by
  let P := fun j (p : Dual n) => p (Z j)+k j*supVal (H j) p
  have hP : ∀ j, ∀ y∈shell (H j) (Z j) (k j), ∀ p : Dual n, p y≤P j p := by
    rintro j _ ⟨y,hy,rfl⟩ p
    rw [map_add,map_smul,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sup_mem (hv j) hy p) (hκ j).le)
  obtain ⟨r,p,hp,hi,he⟩ := extract_cost hn hk h₀ hu hs hd hδ hP
  obtain ⟨l,hl,hh⟩ := extract_trace hk h₀ hu hs hv hf ht hp
  let u := p ∘ l
  have hu' : Tendsto u atTop atTop := hp.tendsto_atTop.comp hl.tendsto_atTop
  filter_upwards [hi,he,hh,(hs.normals hk hu h₀).1] with ω hω he' hh' hν
  have h₁ := hω.comp hl.tendsto_atTop
  have h₂ := (hd'.comp hu').mul h₁
  have h₃ := (hα.comp hu').mul h₁
  have h₄ := OA.apply_limit (hν.comp hu') (hz.comp hu')
  have h₅ := (((hα.mul hκ').comp hu').mul hh').add (hβ.comp hu')
  rw [mul_zero] at h₂ h₃
  rw [mul_one] at h₅
  apply le_of_tendsto_of_tendsto (h₅.sub h₄) h₃
  filter_upwards [hl.tendsto_atTop.eventually he',
    h₂.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hj hj'
  let i := u j
  let v := nu (S i) 0 ω
  have hv' : supVal (S i) v=1 := hj.1
  have hc : 1-P i v≤d i*charge (S i) (P i) (d i) r ω :=
    (min_le_iff.mp hj.2).resolve_left (not_le_of_gt hj')
  change d i/q₀ i*k i*((supVal (S i) v-supVal (H i) v)/d i)+(1-k i)/q₀ i-
    v ((q₀ i)⁻¹ • Z i)≤d i/q₀ i*charge (S i) (P i) (d i) r ω
  rw [hv',map_smul,smul_eq_mul,div_mul_eq_mul_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hc (hq i).le |>.trans_eq
    (div_mul_eq_mul_div _ _ _).symm)
  unfold P
  have := hd i
  have := hq i
  field_simp
  ring

end Planar.PC