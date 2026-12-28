import NSMoments
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

theorem order_tv (hf : Law s f) (hg : Law s g) (h : ∀ y≥0, level f y ⊆ level g y) :
    BL.tv f g ≤ M f / M g - 1 := by
  have hh (x) : f x ≤ M f / M g * g x := by
    rcases (hf.nonneg x).eq_or_lt with hx|hx
    · rw [←hx]
      exact mul_nonneg (div_nonneg hf.M_eq.1.le hg.M_eq.1.le) (hg.nonneg x)
    let y := Real.log (M f/f x)
    have hy : 0≤y := Real.log_nonneg ((one_le_div hx).mpr (hf.M_eq.2 x))
    have he : Real.exp (-y) = f x/M f := by
      rw [Real.exp_neg,Real.exp_log (div_pos hf.M_eq.1 hx),inv_div]
    have hi : x∈level f y := by
      change M f*Real.exp (-y) ≤ f x
      rw [he,mul_div_cancel₀ _ hf.M_eq.1.ne']
    have ht : M g*Real.exp (-y) ≤ g x := h y hy hi
    rw [he] at ht
    have h₁ := hf.M_eq.1
    have h₂ := hg.M_eq.1
    rw [←mul_div_assoc] at ht
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    linarith only [(div_le_iff₀ h₁).mp ht]
  refine (JGTV.normalize_tv hf hg (M f/M g)).trans ?_
  simp_rw [show ∀ x, |f x-M f/M g * g x| = M f/M g*g x - f x from fun x => by rw [abs_of_nonpos (sub_nonpos.mpr (hh x)),neg_sub]]
  rw [integral_sub (hg.integrable.const_mul _) hf.integrable,integral_const_mul,hg.mass,hf.mass,mul_one]

theorem Shrink.convergence (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Shrink U K) :
    Tendsto (fun j => V.errorV s (density s (U j))) atTop (𝓝 (V.errorV s (density s K))) ∧
    Tendsto (fun j => BL.tv (density s K) (density s (U j))) atTop (𝓝 0) ∧
    Tendsto (fun j => FP.dist s (density s (U j))) atTop (𝓝 (FP.dist s (density s K))) := by
  obtain ⟨hp,hm,he⟩ := parameters hn hs h.limit
  have h₀ := h.moments hn hs (show 0≤2 by decide)
  have h₁ := h.moments hn hs (show 1≤2 by decide)
  have h₂ := h.moments hn hs (le_refl 2)
  have hi (j) := parameters hn hs (h.flow j)
  obtain ⟨hf,_,hl⟩ := realize hn hs h.limit
  have hg (j) := realize hn hs (h.flow j)
  have hM : Tendsto (fun j => M (density s (U j))) atTop (𝓝 (M (density s K))) := by
    rw [hm]
    exact (h₀.inv₀ hp.ne').congr fun j => (hi j).2.1.symm
  have hv : Tendsto (fun j => BL.tv (density s K) (density s (U j))) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x:=M (density s K)) |>.div hM hf.M_eq.1.ne').sub_const 1
    rw [div_self hf.M_eq.1.ne',sub_self] at ht
    refine squeeze_zero (fun _ => FP.tv_nonneg ..) (fun j => order_tv hf (hg j).1 ?_) ht
    intro y hy
    rw [hl _ hy,(hg j).2.2 _ hy]
    exact h.incl j _

  refine ⟨?_,hv,?_⟩
  · rw [he]
    have ht := ((h₂.div h₀ hp.ne').sub ((h₁.div h₀ hp.ne').pow 2)).const_sub (Ref.sigma2 n s+1)
    exact ht.congr fun j => (hi j).2.2.symm
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hv
  rw [Real.dist_eq,abs_sub_comm]
  exact NL.dist_le hn hs hf (hg j).1
end Planar.NS
