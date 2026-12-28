import XSReal
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

def family (s : ℝ) (A : Set KG.E) (γ : ℝ) := NL.density s (body A γ)

theorem attain (hs : 0<1+2*s) (hq : QData s U V₁) (ha : LX.Peak U V₁ c)
    (h : Eligible S U V₁ c) :
    let F := family s A
    let e := fun γ => V.errorV s (F γ)
    (∀ γ>0, Tile s A γ (F γ) ∧ e γ=((S.width*γ)/(2+(1+2*s)*(S.width*γ)))^2) ∧
    Tendsto e (𝓝[>] (0:ℝ)) (𝓝[>] 0) ∧
    Tendsto (fun γ => FP.dist s (F γ)/Real.sqrt (e γ)) (𝓝[>] (0:ℝ))
      (𝓝 (OK.sharp s U V₁ c)) ∧
    Tendsto (fun γ => FP.dist s (F γ)/FP.modulus 2 s (e γ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let F := family s A
  let e := fun γ => V.errorV s (F γ)
  have hW := S.pos
  have hj (γ : ℝ) (hγ : 0<γ) : Tile s A γ (F γ) ∧
      e γ=((S.width*γ)/(2+(1+2*s)*(S.width*γ)))^2 := by
    have hj := realize hs S h.1 h.2.2.1 hγ.le
    exact ⟨hj,hj.gap hs S h.1 hγ.le⟩
  have hv (γ : ℝ) (hγ : 0<γ) : 0<e γ := by rw [(hj γ hγ).2];positivity
  have hi : Tendsto (fun γ : ℝ => γ) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun γ => 2+(1+2*s)*(S.width*γ)) (𝓝[>] (0:ℝ)) (𝓝 2) := by
    simpa only [mul_zero,add_zero] using ((hi.const_mul S.width).const_mul (1+2*s)).const_add 2
  have ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun γ hγ => hv γ hγ⟩
    have hh := (((hi.const_mul S.width).div hd two_ne_zero).pow 2)
    rw [mul_zero,zero_div,zero_pow (by decide : (2:ℕ)≠0)] at hh
    exact hh.congr' (eventually_mem_nhdsWithin.mono fun γ hγ => (hj γ hγ).2.symm)
  have hm := (PZ.limit (adm hs) hq ha).comp ht
  have hp := OK.positive hs ha
  have hl : Tendsto (fun γ => FP.dist s (F γ)/Real.sqrt (e γ)) (𝓝[>] (0:ℝ))
      (𝓝 (OK.sharp s U V₁ c)) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      have hcoef : OK.sharp s U V₁ c*S.width/2=S.width*U c*weight0 s 1 := by
        have hc := LB.coefficient (H:=U c) hs one_pos
        rw [show V₀ 1=1 by norm_num [V₀],one_mul,mul_one] at hc
        rw [OK.sharp,(OK.at_peak hs (OK.left hs) hq ha).2.1,← hc]
        ring
      obtain ⟨b,hb,hb'⟩ := exists_between (show max 0 (r*S.width/2)<S.width*U c*weight0 s 1 by
        rw [←hcoef]
        exact max_lt (by positivity) (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hr hW) two_pos))
      obtain ⟨hb₀,hb₁⟩ := max_lt_iff.mp hb
      have hr' : r<b*2/S.width := (lt_div_iff₀ hW).mpr ((div_lt_iff₀ two_pos).mp hb₁)
      filter_upwards [self_mem_nhdsWithin, distance hs hq ha h hb₀ hb',
        ((hd.const_mul b).div_const S.width).eventually_const_lt hr'] with γ hγ he hx
      have hγ' : 0<γ := hγ
      refine hx.trans_le ?_
      refine le_trans ?_ (div_le_div_of_nonneg_right (he _ (hj γ hγ').1) (Real.sqrt_nonneg _))
      rw [(hj γ hγ').2,Real.sqrt_sq (by positivity)]
      exact le_of_eq (by field_simp;ring)
    intro r hr
    filter_upwards [self_mem_nhdsWithin,hm.eventually_lt_const hr] with γ hγ he
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (HB.modulus_le (by decide) (adm hs) (hj γ hγ).1.law le_rfl) (Real.sqrt_nonneg _)) he
  refine ⟨hj,ht,hl,?_⟩
  have hh := hl.div hm hp.ne'
  rw [div_self hp.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (hv γ hγ)).ne' _ _

end Planar.XS
