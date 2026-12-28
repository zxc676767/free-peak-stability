import JSGrowth

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem last_root (hs : 0<1+(n:ℝ)*s) (hb : 0<b) {ε : ℝ} (he : 0<ε)
    (ht : ε<V.gap n s b) :
    ∃ d ∈ Ioo 0 b, V.gap n s d=ε ∧ ∀ c∈Icc 0 b, V.gap n s c≤ε → c≤d := by
  let H (x : ℝ) := V.gap n s (max x 0)
  have hc : Continuous H := (V.gap_continuous hs).comp_continuous
    (continuous_id.max continuous_const) (fun x => (show (0:ℝ) ≤ max x 0 from le_max_right x 0))
  have hb' : H b=V.gap n s b := by simp [H,max_eq_left hb.le]
  have h₀ : H 0=0 := by simp [H,V.gap_zero hs]
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show ε∈Icc (H 0) (H b) from ⟨h₀.trans_le he.le,ht.le.trans_eq hb'.symm⟩)
  have hK : IsCompact (Icc 0 b ∩ H ⁻¹' {ε}) := isCompact_Icc.inter_right
    (isClosed_singleton.preimage hc)
  obtain ⟨d,⟨hd,hd'⟩,hmax⟩ := hK.exists_isMaxOn ⟨x,hx,hx'⟩ continuousOn_id
  change H d=ε at hd'
  refine ⟨d,⟨hd.1.lt_of_ne ?_,hd.2.lt_of_ne ?_⟩,?_,?_⟩
  · rintro rfl
    exact he.ne (h₀.symm.trans hd')
  · rintro rfl
    exact ht.ne (hd'.symm.trans hb')
  · simpa only [H,max_eq_left hd.1] using hd'
  intro c hc' hw
  have hh : H c ≤ ε := by simpa only [H,max_eq_left hc'.1] using hw
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hc'.2 hc.continuousOn
    (show ε∈Icc (H c) (H b) from ⟨hh,ht.le.trans_eq hb'.symm⟩)
  exact hy.1.trans (hmax (show y∈Icc 0 b ∩ H ⁻¹' {ε} from
    ⟨⟨hc'.1.trans hy.1,hy.2⟩,hy'⟩))

theorem profile_if (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hc : 0<c)
    (hm : BL.mean f=avg n (BP.high s c)) (he : V.errorV s f≤V.gap n s c) :
    BL.ProfileOf f (BP.high s c) := by
  obtain ⟨g,hg,_,hp,hu,hv⟩ := BL.realize hn hs one_pos (high_arc s hc.le)
  have H := BL.upper hf hg hn hs hc hp (hm.trans hu.symm)
  apply H.eq.mp
  rw [V.errorV,V.gap,← hv] at he
  exact le_antisymm H.le ((sub_le_sub_iff_left _).mp he)

end Planar.JS
