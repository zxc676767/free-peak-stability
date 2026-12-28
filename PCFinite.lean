import PCProbe
import PCGap
import PCRadius
import PCPeak
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}
variable {X Y Z W : Set (Space (m+2))}
  {F : ℝ → Space (m+2) → ℝ} {P : ι → Dual (m+2)}
  {u₀ : Space (m+2)} {x : ℝ}

open NI NN
variable [Fintype ι]

/-- For a fixed polyhedral base, any increment independent modulo
homotheties and translations yields a strict first-order TV obstruction. -/
theorem free_separation (hX : PR.Solid X) (hY : PR.Solid Y) (hz : 0∈X) (he : X=cell P h)
    (hp : ∀ j, P j u₀<h j) (hi : ∀ i, Facet P h i)
    (hI : Independent P h (fun i => supVal Y (P i))) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hF : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (F τ) ∧ ∀ y>0, level (F τ) y=T s y • X + τ • Y) :
    ∃ d>0, ∀ᶠ τ in 𝓝[>] (0:ℝ), d*τ≤FP.dist s (F τ) := by
  have hn : 0<m+2 := by omega
  have hM := peak_limit hX hY hs (F:=F)
    (hF.mono fun _ h => ⟨h.1,fun y hy => congrArg volume.real (h.2 y hy)⟩)
  have hM₀ := inv_pos.mpr (mul_pos hX.pos (FG.J_pos hs))
  obtain ⟨l,hl,R,hR,c,hc,h𝓡⟩ := uniform_radii hn hX hY hz s
  have h₁:=T_pos s zero_lt_one
  have h₄:=T_pos s (by norm_num : (0:ℝ)<4)
  obtain ⟨d,hd,hgap⟩ := normalized_gap hX hY he hp hi hI (div_pos h₁ hR) (div_pos h₄ hl) hc
  let k := (volume.real X*FG.J (m+2) s 0)⁻¹/2
  have hk : 0<k := half_pos hM₀
  refine ⟨d*(l^(m+2)*(k*Real.exp (-4)))/8,by positivity,?_⟩
  filter_upwards [hF,h𝓡,hgap,hM.eventually_const_lt (half_lt_self hM₀)] with τ hf hr hg hm
  have hu (y : ℝ) (hy : y∈Ioo (1:ℝ) 4) :
      T s y / volRadius (T s y • X+τ • Y) ∈ Icc (T s 1/R) (T s 4/l) := by
    obtain ⟨hy₁,hy₂⟩ := hr.1 y hy
    have hv := hl.trans_le hy₁
    exact ⟨(div_le_div_iff₀ hR hv).mpr
      (mul_le_mul (T_strict s hy.1).le hy₂ hv.le (T_pos s (zero_lt_one.trans hy.1)).le),
      (div_le_div_iff₀ hv hl).mpr (mul_le_mul (T_strict s hy.2).le hy₁ hl.le h₄.le)⟩
  have hv (y : ℝ) (hy : y∈Ioo (1:ℝ) 4) : l≤volRadius (level (F τ) y) := by
    rw [hf.2 y (zero_lt_one.trans hy.1)]
    exact (hr.1 y hy).1
  rw [show d*(l^(m+2)*(k*Real.exp (-4)))/8*τ= τ*d*(l^(m+2)*(k*Real.exp (-4)))/8 by ring]
  apply tv_lower hf.1 hn hs hm.le hk hl hv
  intro z a ha b hb
  have ha' : a∈Ioo (1:ℝ) 4:=⟨ha.1,ha.2.trans (by norm_num)⟩
  have hb' : b∈Ioo (1:ℝ) 4:=⟨(by norm_num : (1:ℝ)<3).trans hb.1,hb.2⟩
  have h₀ := zero_lt_one.trans ha'.1
  have h₀' := zero_lt_one.trans hb'.1
  rw [hf.2 a h₀,hf.2 b h₀']
  exact hg _ _ (T_pos s h₀) (T_pos s h₀') (hu a ha') (hu b hb') (hr.2 a ha b hb) z

end Planar.PC