import FSOCap

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}
variable {K : Set (Space 1)} {y : Space 1}

theorem usc_gauge (hm : 0 < m) (hd : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space 1) :
    UpperSemicontinuous (cap s c m K z : Space 1 → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro C
  by_cases hc : C ≤ 0
  · have he : (cap s c m K z : Space 1 → ℝ) ⁻¹' Ici C = univ :=
      eq_univ_of_forall fun x => hc.trans (bounds hm s c K z x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : C ≤ m
  · let y := Real.log (m/C)
    have hc' : 0 < C := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : m * Real.exp (-y) = C := by
      rw [Real.exp_neg,Real.exp_log (div_pos hm hc'),inv_div,mul_div_cancel₀ _ hm.ne']
    have e : (cap s c m K z : Space 1 → ℝ) ⁻¹' Ici C =
        ⋂ t ∈ Ioi y, shell K z (T s t+c) := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_iInter]
      constructor
      · intro hx t ht
        apply (level_cap hm hd h h0 (hy.trans_lt ht)).mp
        apply le_trans _ hx
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (show y < t from ht).le)) hm.le).trans_eq he
      intro hx
      have hc₀ : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
      have hl := (hc₀.tendsto y).mono_left (nhdsWithin_le_nhds (s:=Ioi y))
      rw [he] at hl
      exact le_of_tendsto hl (Eventually.mono self_mem_nhdsWithin
        (fun t ht => (level_cap hm hd h h0 (hy.trans_lt ht)).mpr (hx t ht)))
    rw [e]
    exact isClosed_iInter (fun t => isClosed_iInter (fun _ => (shell_compact h z (T s t+c)).isClosed))
  · have he : (cap s c m K z : Space 1 → ℝ) ⁻¹' Ici C = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (bounds hm s c K z x).2)
    rw [he]
    exact isClosed_empty

theorem interp (hm : 0 < m) (hd : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hx : m*Real.exp (-u) ≤ cap s c m K z x)
    (hy : m*Real.exp (-v) ≤ cap s c m K z y) :
    0 < cap s c m K z (a • x + b • y) ∧
    T s (Real.log (m / cap s c m K z (a • x + b • y))) ≤ a*T s u + b*T s v := by
  obtain ⟨t,ht,et⟩ := PR.blend_time s hu hv ha hb he
  have hmix := shell_mix h (add_pos_of_pos_of_nonneg (T_pos s hu) hd) (add_pos_of_pos_of_nonneg (T_pos s hv) hd) ha hb he
    ((level_cap hm hd h h0 hu).mp hx) ((level_cap hm hd h h0 hv).mp hy)
  rw [show a * (T s u + c) + b * (T s v + c) = T s t + c by linear_combination et + c*he] at hmix
  have hh := (level_cap (z:=z) hm hd h h0 ht).mpr hmix
  have hp := (mul_pos hm (Real.exp_pos _)).trans_le hh
  exact ⟨hp,((T_strict s).monotone ((PR.log_level hm hp t).mp hh)).trans_eq et.symm⟩

theorem join_levels (hm : 0 < m) (hd : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : 0 < cap s c m K z x) (hy : 0 < cap s c m K z y) :
    0 < cap s c m K z (a • x + b • y) ∧
    T s (Real.log (m / cap s c m K z (a • x + b • y))) ≤
      a*T s (Real.log (m / cap s c m K z x)) + b*T s (Real.log (m / cap s c m K z y)) := by
  let u := Real.log (m / cap s c m K z x)
  let v := Real.log (m / cap s c m K z y)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hx).mpr (bounds hm s c K z x).2)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div hy).mpr (bounds hm s c K z y).2)
  have h₀ (δ : ℝ) (hδ : 0 < δ) :=
    interp hm hd h h0 ha hb he (add_pos_of_nonneg_of_pos hu hδ)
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

theorem cost (hm : 0 < m) (hd : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) :
    ConvexOn ℝ (positive (cap s c m K z : Space 1 → ℝ)) (fun x => T s (-Real.log (cap s c m K z x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (join_levels hm hd h h0 ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : Space 1) (hw : 0 < cap s c m K z w) :
      T s (Real.log (m/cap s c m K z w)) =
      T s (Real.log m)+Real.exp (-s*Real.log m)*T s (-Real.log (cap s c m K z w)) := by
    rw [Real.log_div hm.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨hp,hg⟩ := join_levels hm hd h h0 ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ hp] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log m))
  linarith only [hg,congrArg (fun r => r*T s (Real.log m)) he]

end Planar.FSO
