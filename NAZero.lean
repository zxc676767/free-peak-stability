import NAValue
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem zero_case (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (he : V.errorV s f = 0) :
    read s u v f = FP.dist s f ∧ ∀ g, Law s g →
      cost s u v (M f) (level f u) (level f v) g = BL.tv f g := by
  have hm := (TD.zero_iff hf hn hs).mp ((V.zero_dist hf hn hs).mpr he)
  have hp (x : ℝ) (hx : 0<x) : profile s f x = target n s*T s x := by
    have hd := V.Cmp.root_error hn hs hf (profile_arc hf hn) (profile_tilt hf hn) hx
    rw [TS.deficit,hm,sub_self,mul_zero] at hd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd)
  have hk : slopeF s u v f = target n s := by
    rw [slopeF,JS.slope,hp u h.lo,hp v (h.lo.trans h.hi),←mul_sub,
      mul_div_cancel_right₀ _ (sub_pos.mpr (T_strict s h.hi)).ne']
  have hc : offsetF s u v f = 0 := by
    unfold offsetF offset
    rw [←slopeF,hk,hp u h.lo,mul_div_cancel_left₀ _ (target_pos hs).ne',sub_self]
  have hh : Cross s u v (profile s f) (secant s u v f) :=
    secant_cross (profile_arc hf hn) h.lo h.hi (hk.symm ▸ target_pos hs : 0 < slopeF s u v f)
  have hr : JS.residual s u v f = 0 := by
    unfold JS.residual JS.weight
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [JS.diff,secant,model,BP.high,hc,hk,hp x hx]
  have aux {x z : ℝ} (ht : |x-z| ≤ JS.residual s u v f/2) : x=z := by
    rw [hr,zero_div] at ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  exact ⟨aux (value_bound hn hs hf hh),fun _ hg => aux (cost_bound hn hs hf hh hg).2⟩

theorem local_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∃ ρ>0, ∀ f : Space n → ℝ, Law s f → V.errorV s f < ρ →
      |read s u v f - FP.dist s f| ≤ C * V.errorV s f ∧
      ∀ g, Law s g → |cost s u v (M f) (level f u) (level f v) g - BL.tv f g|
        ≤ C * V.errorV s f := by
  obtain ⟨C,hC,hb⟩ := uniform hn hs h
  obtain ⟨ρ,hρ,hi⟩ := near_iff.mp hb
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro f hf he
  have hp : 0 ≤ V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
  rcases hp.eq_or_lt with h0|h0
  · obtain ⟨hv,hg⟩ := zero_case hn hs h hf h0.symm
    rw [←h0,hv]
    exact ⟨by simp,fun g h' => by simp [hg g h']⟩
  exact hi f hf ⟨h0,he⟩
end Planar.NA
