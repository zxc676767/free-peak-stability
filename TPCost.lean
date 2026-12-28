import TPGauge
import PRShape

/-! Interpolation of the transformed gauge levels extends to plateau
points by a right limit. This yields all three density conventions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem usc_gauge (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space n) :
    UpperSemicontinuous (gauge s m K z : Space n → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c ≤ 0
  · have he : (gauge s m K z : Space n → ℝ) ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun x => hc.trans (bounds hm s K z x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : c ≤ m
  · let y := Real.log (m/c)
    have hc' : 0 < c := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : m * Real.exp (-y) = c := by
      rw [Real.exp_neg,Real.exp_log (div_pos hm hc'),inv_div,mul_div_cancel₀ _ hm.ne']
    have e : (gauge s m K z : Space n → ℝ) ⁻¹' Ici c =
        ⋂ t ∈ Ioi y, shell K z (T s t) := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_iInter]
      constructor
      · intro hx t ht
        apply (level_gauge hm h h0 (hy.trans_lt ht)).mp
        apply le_trans _ hx
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (show y < t from ht).le)) hm.le).trans_eq he
      intro hx
      have hc₀ : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
      have hl := (hc₀.tendsto y).mono_left (nhdsWithin_le_nhds (s:=Ioi y))
      rw [he] at hl
      exact le_of_tendsto hl (Eventually.mono self_mem_nhdsWithin
        (fun t ht => (level_gauge hm h h0 (hy.trans_lt ht)).mpr (hx t ht)))
    rw [e]
    exact isClosed_iInter (fun t => isClosed_iInter (fun _ => (shell_compact h z (T s t)).isClosed))
  · have he : (gauge s m K z : Space n → ℝ) ⁻¹' Ici c = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (bounds hm s K z x).2)
    rw [he]
    exact isClosed_empty

theorem interp (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hx : m*Real.exp (-u) ≤ gauge s m K z x)
    (hy : m*Real.exp (-v) ≤ gauge s m K z y) :
    0 < gauge s m K z (a • x + b • y) ∧
    T s (Real.log (m / gauge s m K z (a • x + b • y))) ≤ a*T s u + b*T s v := by
  obtain ⟨t,ht,et⟩ := PR.blend_time s hu hv ha hb he
  have hmix := shell_mix h (T_pos s hu) (T_pos s hv) ha hb he
    ((level_gauge hm h h0 hu).mp hx) ((level_gauge hm h h0 hv).mp hy)
  rw [et] at hmix
  have hh := (level_gauge (z:=z) hm h h0 ht).mpr hmix
  have hp := (mul_pos hm (Real.exp_pos _)).trans_le hh
  exact ⟨hp,((T_strict s).monotone ((PR.log_level hm hp t).mp hh)).trans_eq et.symm⟩

theorem join_levels (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : 0 < gauge s m K z x) (hy : 0 < gauge s m K z y) :
    0 < gauge s m K z (a • x + b • y) ∧
    T s (Real.log (m / gauge s m K z (a • x + b • y))) ≤
      a*T s (Real.log (m / gauge s m K z x)) + b*T s (Real.log (m / gauge s m K z y)) := by
  let u := Real.log (m / gauge s m K z x)
  let v := Real.log (m / gauge s m K z y)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hx).mpr (bounds hm s K z x).2)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div hy).mpr (bounds hm s K z y).2)
  have h₀ (δ : ℝ) (hδ : 0 < δ) :=
    interp hm h h0 ha hb he (add_pos_of_nonneg_of_pos hu hδ)
      (add_pos_of_nonneg_of_pos hv hδ)
      ((PR.log_level hm hx _).mpr (le_add_of_nonneg_right hδ.le))
      ((PR.log_level hm hy _).mpr (le_add_of_nonneg_right hδ.le))
  have hc : Continuous (fun δ => a*T s (u+δ)+b*T s (v+δ)) :=
    (continuous_const.mul ((T_continuous s).comp (continuous_const.add continuous_id))).add
      (continuous_const.mul ((T_continuous s).comp (continuous_const.add continuous_id)))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [add_zero] at ht
  refine ⟨(h₀ 1 zero_lt_one).1,ge_of_tendsto ht ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h₀ δ hδ).2

theorem cost (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) :
    ConvexOn ℝ (positive (gauge s m K z : Space n → ℝ)) (fun x => T s (-Real.log (gauge s m K z x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (join_levels hm h h0 ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : Space n) (hw : 0 < gauge s m K z w) :
      T s (Real.log (m/gauge s m K z w)) =
      T s (Real.log m)+Real.exp (-s*Real.log m)*T s (-Real.log (gauge s m K z w)) := by
    rw [Real.log_div hm.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨hp,hg⟩ := join_levels hm h h0 ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ hp] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log m))
  linarith only [hg,congrArg (fun r => r*T s (Real.log m)) he]

end Planar.TD
