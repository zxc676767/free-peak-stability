import FLTrade
import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

theorem cap_bound (hs : 0 < 1+s) {b : ℝ} (hb : (1+s)/2 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 ≤ c → c < δ → ∀ f g : Space 1 → ℝ,
      Law s f → Law s g → BL.ProfileOf g (BP.high s c) →
      FP.dist s f ≤ BL.tv f g + b*c^2 := by
  have ht := V.Free.lost_limit 1 s
  rw [ref0 hs,one_div,one_div,inv_inv,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at ht
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((V.Flat.small_param s).and (ht.eventually (gt_mem_nhds hb)))
  refine ⟨δ,hδ,?_⟩
  intro c hc hδc f g hf hg hp
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [V.high_zero] at hp
    have hm := (BL.moments hg one_pos (one hs) hp).1
    rw [ref_avg (one hs)] at hm
    simpa using FP.upper (f:=f) hg hm
  obtain ⟨hi,hl⟩ := hδ' (show c ∈ Ioo 0 δ from ⟨h,hδc⟩)
  have he : V.Free.lost 1 s c ≤ b*c^2 :=
    ((div_lt_iff₀ (pow_pos h 2)).mp hl).le
  obtain ⟨k,hk⟩ := V.Free.exists_approx hg one_pos (one hs) hi hp
  exact (FP.upper hk.law hk.mean).trans ((FL.triangle hf hg hk.law).trans
    (add_le_add_left (((hk.bounds one_pos (one hs) hi).2).trans he) _))

end Planar.FS
