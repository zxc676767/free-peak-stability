import BLGauge
import BLVolumes
import PRShape

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}
open ND Dimension
variable {u : ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

theorem gauge_usc (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space n) :
    UpperSemicontinuous (exponentialGauge m K z : Space n → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c ≤ 0
  · have he : (exponentialGauge m K z : Space n → ℝ) ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun x => hc.trans (gauge_bounds hm K z x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : c ≤ m
  · let y := Real.log (m/c)
    have hc' : 0 < c := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : m * Real.exp (-y) = c := by
      rw [Real.exp_neg,Real.exp_log (div_pos hm hc'),inv_div,mul_div_cancel₀ _ hm.ne']
    have e : (exponentialGauge m K z : Space n → ℝ) ⁻¹' Ici c =
        ⋂ t ∈ Ioi y, shell K z t := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_iInter]
      constructor
      · intro hx t ht
        apply (gauge_level hm h h0 (hy.trans_lt ht)).mp
        apply le_trans _ hx
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (show y < t from ht).le)) hm.le).trans_eq he
      intro hx
      have hc₀ : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
      have hl := (hc₀.tendsto y).mono_left (nhdsWithin_le_nhds (s:=Ioi y))
      rw [he] at hl
      exact le_of_tendsto hl (Eventually.mono self_mem_nhdsWithin
        (fun t ht => (gauge_level hm h h0 (hy.trans_lt ht)).mpr (hx t ht)))
    rw [e]
    exact isClosed_iInter (fun t => isClosed_iInter (fun _ => (shell_compact h z t).isClosed))
  · have he : (exponentialGauge m K z : Space n → ℝ) ⁻¹' Ici c = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (gauge_bounds hm K z x).2)
    rw [he]
    exact isClosed_empty

theorem gauge_interp (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hx : m*Real.exp (-u) ≤ exponentialGauge m K z x)
    (hy : m*Real.exp (-v) ≤ exponentialGauge m K z y) :
    0 < exponentialGauge m K z (a • x + b • y) ∧
    T 0 (Real.log (m / exponentialGauge m K z (a • x + b • y))) ≤ a*T 0 u + b*T 0 v := by
  have ht : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_add] at he
      rw [← ha,he,zero_mul,zero_add,one_mul];exact hv
    exact add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb hv.le)
  have hh := (gauge_level (z:=z) hm h h0 ht).mpr (shell_mix h hu hv ha hb he
    ((gauge_level hm h h0 hu).mp hx) ((gauge_level hm h h0 hv).mp hy))
  have hp := (mul_pos hm (Real.exp_pos _)).trans_le hh
  exact ⟨hp,by simpa [T] using ((PR.log_level hm hp _).mp hh)⟩

theorem gauge_join (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : 0 < exponentialGauge m K z x) (hy : 0 < exponentialGauge m K z y) :
    0 < exponentialGauge m K z (a • x + b • y) ∧
    T 0 (Real.log (m / exponentialGauge m K z (a • x + b • y))) ≤
      a*T 0 (Real.log (m / exponentialGauge m K z x)) + b*T 0 (Real.log (m / exponentialGauge m K z y)) := by
  let u := Real.log (m / exponentialGauge m K z x)
  let v := Real.log (m / exponentialGauge m K z y)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hx).mpr (gauge_bounds hm K z x).2)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div hy).mpr (gauge_bounds hm K z y).2)
  have h₀ (δ : ℝ) (hδ : 0 < δ) :=
    gauge_interp hm h h0 ha hb he (add_pos_of_nonneg_of_pos hu hδ)
      (add_pos_of_nonneg_of_pos hv hδ)
      ((PR.log_level hm hx _).mpr (le_add_of_nonneg_right hδ.le))
      ((PR.log_level hm hy _).mpr (le_add_of_nonneg_right hδ.le))
  have hc : Continuous (fun δ => a*T 0 (u+δ)+b*T 0 (v+δ)) :=
    (continuous_const.mul ((T_continuous 0).comp (continuous_const.add continuous_id))).add
      (continuous_const.mul ((T_continuous 0).comp (continuous_const.add continuous_id)))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [add_zero] at ht
  refine ⟨(h₀ 1 zero_lt_one).1,ge_of_tendsto ht ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h₀ δ hδ).2

theorem gauge_cost (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) :
    ConvexOn ℝ (positive (exponentialGauge m K z : Space n → ℝ)) (fun x => T 0 (-Real.log (exponentialGauge m K z x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (gauge_join hm h h0 ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : Space n) (hw : 0 < exponentialGauge m K z w) :
      T 0 (Real.log (m/exponentialGauge m K z w)) =
      T 0 (Real.log m)+Real.exp (-(0:ℝ)*Real.log m)*T 0 (-Real.log (exponentialGauge m K z w)) := by
    rw [Real.log_div hm.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨hp,hg⟩ := gauge_join hm h h0 ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ hp] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(0:ℝ)*Real.log m))
  linarith only [hg,congrArg (fun r => r*T 0 (Real.log m)) he]

end Planar.BL
