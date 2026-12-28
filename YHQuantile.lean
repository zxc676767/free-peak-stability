import YHBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

theorem b_strict (hs : 0<1+(n:ℝ)*s) : StrictMonoOn (b n s) (Ioo (-1:ℝ) 1) := by
  intro u hu v hv huv
  apply ((massTo_strict n s).lt_iff_lt (b_pos hs hu).le (b_pos hs hv).le).mp
  rw [massTo,massTo,b_mass hs hu,b_mass hs hv]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (FG.J_pos hs)) two_pos

theorem b_contAt (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    ContinuousAt (b n s) c := by
  have hp := b_pos hs hc
  have ht : Continuous (fun z : ℝ => (1+z)*FG.J n s 0/2) := by fun_prop
  have h : Tendsto (fun z => massTo n s (b n s z)) (𝓝 c) (𝓝 (massTo n s (b n s c))) := by
    rw [show massTo n s (b n s c)=(1+c)*FG.J n s 0/2 from b_mass hs hc]
    exact (ht.tendsto c).congr' ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hc)).mono fun _ hz => (b_mass hs hz).symm)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro t ht
    by_cases hv : 0≤t
    · have hm := (massTo_strict n s) hv hp.le ht
      filter_upwards [isOpen_Ioo.mem_nhds hc,h.eventually_const_lt hm] with u hu hu'
      exact ((massTo_strict n s).lt_iff_lt hv (b_pos hs hu).le).mp hu'
    filter_upwards [isOpen_Ioo.mem_nhds hc] with u hu
    exact (lt_of_not_ge hv).trans (b_pos hs hu)
  intro t ht
  have hv := (hp.trans ht).le
  have hm := (massTo_strict n s) hp.le hv ht
  filter_upwards [isOpen_Ioo.mem_nhds hc,h.eventually_lt_const hm] with u hu hu'
  exact ((massTo_strict n s).lt_iff_lt (b_pos hs hu).le hv).mp hu'

theorem b_cont (hs : 0<1+(n:ℝ)*s) : ContinuousOn (b n s) (Ioo (-1:ℝ) 1) :=
  fun _ hc => (b_contAt hs hc).continuousWithinAt

theorem a_pos (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) : 0<a n s c :=
  inv_pos.mpr (T_pos s (b_pos hs hc))

theorem a_contAt (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    ContinuousAt (a n s) c :=
  ((T_continuous s).continuousAt.comp (b_contAt hs hc)).inv₀ (T_pos s (b_pos hs hc)).ne'

theorem a_cont (hs : 0<1+(n:ℝ)*s) : ContinuousOn (a n s) (Ioo (-1:ℝ) 1) :=
  fun _ hc => (a_contAt hs hc).continuousWithinAt

theorem a_strict (hs : 0<1+(n:ℝ)*s) : StrictAntiOn (a n s) (Ioo (-1:ℝ) 1) :=
  fun _ hu _ hv huv => (inv_lt_inv₀ (T_pos s (b_pos hs hv)) (T_pos s (b_pos hs hu))).mpr
    (T_strict s (b_strict hs hu hv huv))

theorem a_zero_lt (hn : 0<n) (hs : 0<1+(n:ℝ)*s) : a n s 0 < q n s := by
  rw [a_zero hs]
  exact ZZ.mode hn hs

/-- The mean of the reciprocal clock is the quantile at a strictly
negative bias. This eliminates any need for infinite endpoint values. -/
theorem a_mean (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ c∈Ioo (-1:ℝ) 0, a n s c=q n s := by
  have ht := (cut_spec hs).1
  have hq : 0<q n s := div_pos hs (by positivity)
  have h₁ : (q n s)⁻¹<T s (cut n s) := by
    have h := (inv_lt_inv₀ hq (inv_pos.mpr (T_pos s ht))).mpr (ZZ.mode hn hs)
    simpa only [inv_inv] using h
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc ht.le (T_continuous s).continuousOn
    (show (q n s)⁻¹ ∈ _ from ⟨by rw [T_zero];exact (inv_pos.mpr hq).le,h₁.le⟩)
  have hy₀ : 0<y := (T_strict s).lt_iff_lt.mp (by rw [T_zero,he];exact inv_pos.mpr hq)
  have hy₁ : y<cut n s := (T_strict s).lt_iff_lt.mp (he.trans_lt h₁)
  have hJ := FG.J_pos hs
  let c := 2*massTo n s y/FG.J n s 0-1
  have h₀ : 0<massTo n s y := by
    simpa [massTo] using massTo_strict n s (left_mem_Ici) hy₀.le hy₀
  have h₂ := massTo_strict n s hy₀.le ht.le hy₁
  rw [show massTo n s (cut n s)=FG.J n s 0/2 from (cut_spec hs).2.1] at h₂
  have hc : c∈Ioo (-1:ℝ) 0 := by
    refine ⟨by unfold c; linarith only [div_pos (show 0<2*massTo n s y by positivity) hJ],
      sub_neg.mpr ((div_lt_iff₀ hJ).mpr (by linarith only [h₂]))⟩
  have he' : b n s c=y := by
    apply b_unique hs ⟨hc.1,hc.2.trans zero_lt_one⟩ hy₀
    change massTo n s y=_
    unfold c
    field_simp
  exact ⟨c,hc,by rw [a,he',he,inv_inv]⟩

end Planar.YH
