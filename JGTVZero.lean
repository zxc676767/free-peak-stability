import JGTVEquiv

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem zero_shape (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : JS.Roots n s u v)
    (hf : Law s f) (he : V.errorV s f=0) : shapeDist s u v f = 0 := by
  have hm : mean f = Center.mu n s := (hf.var_sharp hn hs).2.mp
    (sub_eq_zero.mp he).symm
  obtain ⟨z,W,hW,h₀,_,hG⟩ := (TD.gauges hn hs hf.M_eq.1).mp ⟨hf,rfl,hm⟩
  have hv := h.lo.trans h.hi
  have hp := hf.M_eq.1
  have hvol (y : ℝ) (hy : 0<y) :
      JS.profile s f y^n=M f*((T s y)^n*volume.real W) := by
    have hh : level f y = shell W z (T s y) := by
      ext x
      rw [level,mem_setOf_eq]
      exact (congrArg (fun F => M f*Real.exp (-y) ≤ F x) hG).to_iff.trans
        (TD.level_gauge hp hW h₀ hy)
    rw [JS.profile_pow hf hn,hh,shell_vol _ _ (T_pos s hy).le]
  have hF := JS.profile_arc hf hn
  have hlt : JS.profile s f u < JS.profile s f v := by
    by_contra! hh
    have hle := pow_le_pow_left₀ (hF.pos v hv).le hh n
    rw [hvol u h.lo,hvol v hv] at hle
    exact (not_le.mpr (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (T_strict s h.hi) (T_pos s h.lo).le hn.ne') hW.pos) hp)) hle
  have hk : 0<JS.slopeF s u v f :=
    div_pos (sub_pos.mpr hlt) (sub_pos.mpr (T_strict s h.hi))
  have hc : 0≤JS.offsetF s u v f := JS.offset_nn hF h.lo h.hi hk
  have hx (y : ℝ) (hy : 0<y) : SameRay W (H s u v f z y) := by
    have hne : M f*Real.exp (-y) ≠ M f := (mul_lt_of_lt_one_right hp
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))).ne
    have hr := mul_pos (scale_pos hf hk) (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
    obtain ⟨A,hA,hS⟩ := aligned hf hf hW h₀ hG hne hr
    have hx : H s u v f z y=A := by
      ext x
      change z+(scale s u v f*(T s y+JS.offsetF s u v f)) • x ∈ BP.K s f (T s y) ↔ x∈A
      rw [BP.K_T]
      change z+(scale s u v f*(T s y+JS.offsetF s u v f)) • x ∈ HI.slice f (M f) y ↔ x∈A
      rw [hS,shell_iff hr,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
    exact hx.symm ▸ hA
  have ha := hx u h.lo
  have hb := hx v hv
  have hA := ray_compact hW ha
  have hB := ray_compact hW hb
  obtain ⟨h₁,h₂⟩ := H_unit hf hn h.lo h.hi hk z
  apply le_antisymm ((shape_le s u v f z).trans ?_) (shape_nonneg _ _ _ _)
  have hl := nested_estimate hA hB hA hB (ray_nested hW h₀ ha hb)
    (p:=0) (q:=0) (by simp [delta]) (by simp [delta]) (by simp [h₁]) (by simp [h₂])
  exact hl.trans (by norm_num)

end Planar.JGTV
