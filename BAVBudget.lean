import BAVCont

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

variable {E : ℝ} {A : ℝ → ℝ}

/-- Inversion needs no monotonicity. A shrinking upper bracket keeps the
chosen exact budgets in the quadratic regime. -/
theorem invert (hE : 0<E) (hc : ContinuousOn A (Ioi 0))
    (ht : Tendsto (fun t => A t/t^2) (𝓝[>] 0) (𝓝 E)) :
    ∃ d : ℝ → ℝ, Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ b in 𝓝[>] 0, A (d b)=b) ∧
      Tendsto (fun b => d b/Real.sqrt b) (𝓝[>] 0) (𝓝 (1/Real.sqrt E)) := by
  let u := fun b => Real.sqrt (b/(E/2))
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div,Real.sqrt_zero] using (hi.div_const (E/2)).sqrt
  have hu' : ∀ᶠ b in 𝓝[>] 0, 0<u b := by
    filter_upwards [eventually_mem_nhdsWithin] with b hb
    exact Real.sqrt_pos.mpr (div_pos hb (half_pos hE))
  have h₀ : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have h := ht.mul (hi.pow 2)
    rw [zero_pow (by decide : 2≠0),mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht'
    exact div_mul_cancel₀ _ (pow_pos (show 0<t from ht') _).ne'
  let P b t := t∈Ioc (0:ℝ) (u b) ∧ A t=b
  have hex : ∀ᶠ b in 𝓝[>] 0, ∃ t, P b t := by
    have hv := ht.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,hu'⟩)
    filter_upwards [eventually_mem_nhdsWithin,hu',hv.eventually_const_lt (half_lt_self hE)]
      with b hb hu₁ hh
    have hb' : 0<b := hb
    have h₁ := (lt_div_iff₀ (pow_pos hu₁ 2)).mp (show E/2<A (u b)/u b^2 from hh)
    have h₂ : E/2*u b^2=b := by
      rw [show u b=Real.sqrt (b/(E/2)) from rfl,Real.sq_sqrt (div_pos hb' (half_pos hE)).le,
        mul_div_cancel₀ _ (half_pos hE).ne']
    obtain ⟨r,hr,hr',hr''⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
      ((hi.eventually_lt_const hu₁).and (h₀.eventually_lt_const hb'))).exists
    obtain ⟨t,ht',he⟩ := intermediate_value_Icc hr'.le
      (hc.mono (show Icc r (u b)⊆Ioi 0 from fun _ h => hr.trans_le h.1))
      (show b∈Icc (A r) (A (u b)) from ⟨hr''.le,h₂.symm.trans_le h₁.le⟩)
    exact ⟨t,⟨hr.trans_le ht'.1,ht'.2⟩,he⟩
  let d := fun b => if h : ∃ t, P b t then h.choose else 1
  have hd : ∀ᶠ b in 𝓝[>] 0, P b (d b) := by
    filter_upwards [hex] with b hb
    unfold d
    rw [dif_pos hb]
    exact hb.choose_spec
  have hd' : Tendsto d (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hd.mono fun _ h => h.1.1.le)
      (hd.mono fun _ h => h.1.2) hu,hd.mono fun _ h => h.1.1⟩
  refine ⟨d,hd',hd.mono fun _ h => h.2,?_⟩
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div (ht.comp hd').sqrt (Real.sqrt_pos.mpr hE).ne'
  refine h.congr' ?_
  filter_upwards [hd,eventually_mem_nhdsWithin] with b hb hb'
  simp only [Pi.div_apply,Function.comp_apply,hb.2]
  rw [Real.sqrt_div (show (0:ℝ)≤b from (show 0<b from hb').le),Real.sqrt_sq hb.1.1.le,
    one_div,inv_div]

end Planar.BAV
