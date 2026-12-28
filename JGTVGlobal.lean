import JGTVZero

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem shape_le_two (hn : 0<n) (h : JS.Roots n s u v) (hf : Law s f) :
    shapeDist s u v f ≤ 2 := by
  have hv := h.lo.trans h.hi
  have hF := JS.profile_arc hf hn
  have hk : 0≤JS.slopeF s u v f := div_nonneg
    (sub_nonneg.mpr (hF.mono h.lo hv h.hi.le)) (sub_pos.mpr (T_strict s h.hi)).le
  rcases hk.eq_or_lt with hk|hk
  · obtain ⟨z,hz⟩ := hf.attained
    have hu (y : ℝ) (hy : 0<y) : H s u v f z y=univ := by
      ext x
      simp only [H,body,scale,← hk,zero_div,zero_mul,zero_smul,add_zero,BP.K_T,
        level,mem_setOf_eq,mem_univ,iff_true]
      exact (mul_le_of_le_one_right hf.M_eq.1.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le))).trans_eq hz.symm
    apply (shape_le s u v f z).trans
    simp [discrepancy,hu u h.lo,hu v hv,delta]
  have hc := JS.offset_nn hF h.lo h.hi hk
  have hcpt (y : ℝ) (hy : 0<y) : IsCompact (H s u v f 0 y) :=
    (body_solid hf (scale_pos hf hk) hc 0 (MT.T_mem s hy)).compact
  obtain ⟨h₁,h₂⟩ := H_unit hf hn h.lo h.hi hk 0
  apply (shape_le s u v f 0).trans
  have hmid := delta_triangle (hcpt u h.lo) isCompact_empty (hcpt v hv)
  rw [delta_empty,delta_symm ∅,delta_empty,h₁,h₂] at hmid
  exact hmid.trans (by norm_num)

/-- Global reduction to a two-level shape discrepancy for fixed n and s.
The zero-deficit case is included; there is no stability assumption. -/
theorem global_equivalence (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : JS.Roots n s u v) :
    ∃ C > 0, ∀ f : Space n → ℝ, Law s f →
      FP.dist s f ≤ C*(V.errorV s f + shapeDist s u v f) ∧
      shapeDist s u v f ≤ C*(V.errorV s f + FP.dist s f) := by
  obtain ⟨A,hA,ε,hε,hnear⟩ := equivalence hn hs h
  let C := max A (2/ε)
  have hAC : A≤C := le_max_left _ _
  have hC := hA.trans_le hAC
  refine ⟨C,hC,?_⟩
  intro f hf
  have hv : 0≤V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
  have hd := (FP.bounds hf hn hs).1
  have hw := shape_nonneg s u v f
  rcases hv.eq_or_lt with he|he
  · have hz := (FP.bounds hf hn hs).2.trans_eq ((V.zero_dist hf hn hs).mpr he.symm)
    have hs' := zero_shape hn hs h hf he.symm
    rw [hs',← he,le_antisymm hz hd]
    simp
  rcases lt_or_ge (V.errorV s f) ε with hlt|hle
  · obtain ⟨h₁,h₂⟩ := hnear f hf ⟨he,hlt⟩
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hAC (add_nonneg hv hw)),
      h₂.trans (mul_le_mul_of_nonneg_right hAC (add_nonneg hv hd))⟩
  have hcc : 2 ≤ C*V.errorV s f := by
    exact ((div_le_iff₀ hε).mp (show 2/ε≤C from le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hle hC.le)
  constructor
  · linarith only [dist_le_one hf hn hs,hcc,mul_nonneg hC.le hw]
  linarith only [shape_le_two hn h hf,hcc,mul_nonneg hC.le hd]

end Planar.JGTV
