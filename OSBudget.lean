import OKPairLocal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OS
open Dimension ND OK LB
variable {s c : ℝ} {F L : ℝ → ℝ} {ε U Γ : ℕ → ℝ}
  {W : ℕ → E} {G : ℕ → E → ℝ}

theorem budget_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (h : ∀ᶠ i in atTop, 1≤U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (hε : Tendsto ε atTop (𝓝[>] (0:ℝ)))
    (hb : ∀ᶠ i in atTop, V.errorV s (G i)≤ε i) :
    Tendsto (fun i => FP.dist s (G i)/Real.sqrt (ε i)) atTop (𝓝 (sharp s F L c)) ↔
      Tendsto (fun i => V.errorV s (G i)/ε i) atTop (𝓝 1) ∧
      Tendsto U atTop (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) ∧
      Tendsto (fun i => W i 0/Real.sqrt (V.errorV s (G i))) atTop (𝓝 0) := by
  let d := fun i => V.errorV s (G i)
  have ht : ∀ᶠ i in atTop, Trapezoidal s (G i) :=
    h.mono fun _ hj => hj.2.2.trap (zero_lt_one.trans_le hj.1) hj.2.1
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_iff.mp hε).1 (ht.mono fun _ hi => hi.nn hs) hb
  have hi : ∀ᶠ i in atTop, 0<ε i := hε.eventually self_mem_nhdsWithin
  have hx := positive hs hp
  constructor
  · intro H
    have h₀ : ∀ᶠ i in atTop, 0<FP.dist s (G i) := by
      filter_upwards [H.eventually_const_lt hx,hi] with i hj he
      exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr he)).mp hj
    have hv : ∀ᶠ i in atTop, 0<d i := by
      filter_upwards [ht,h₀] with i hj hk
      exact (hj.nn hs).lt_of_ne fun he =>
        hk.ne' ((FS.zero_free hj.law (by decide) (adm hs)).mpr he.symm)
    have he : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd,hv⟩
    have hA : Tendsto (fun i => scoreA s (G i)) atTop (𝓝 (sharp s F L c)) := by
      refine tendsto_order.2 ⟨fun r hr => ?_,fun r hr => ?_⟩
      · filter_upwards [H.eventually_const_lt hr,h₀,hv,hb] with i hj hk hl hm
        exact hj.trans_le (div_le_div_of_nonneg_left hk.le (Real.sqrt_pos.mpr hl)
          (Real.sqrt_le_sqrt hm))
      filter_upwards [he.eventually (trap_upper hs hq hp hr),ht] with i hj hk
      exact hj _ hk rfl
    refine ⟨?_,(trapezoid_iff hs hq hp h he).mp hA⟩
    have hr := (H.div hA hx.ne').pow 2
    rw [div_self hx.ne',one_pow] at hr
    refine hr.congr' ?_
    filter_upwards [h₀,hv,hi] with i hj hk hl
    change (FP.dist s (G i)/Real.sqrt (ε i)/(FP.dist s (G i)/Real.sqrt (d i)))^2=d i/ε i
    rw [show FP.dist s (G i)/Real.sqrt (ε i)/(FP.dist s (G i)/Real.sqrt (d i)) =
      Real.sqrt (d i)/Real.sqrt (ε i) by field_simp;ring,div_pow,Real.sq_sqrt hk.le,Real.sq_sqrt hl.le]
  rintro ⟨hr,hu⟩
  have hv : ∀ᶠ i in atTop, 0<d i := by
    filter_upwards [hr.eventually_const_lt zero_lt_one,hi] with i hj hk
    exact (div_pos_iff_of_pos_right hk).mp hj
  have he : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd,hv⟩
  have hh := ((trapezoid_iff hs hq hp h he).mpr hu).mul hr.sqrt
  rw [Real.sqrt_one,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hv] with i hj
  change FP.dist s (G i)/Real.sqrt (d i)*Real.sqrt (d i/ε i)=_
  rw [Real.sqrt_div hj.le,← mul_div_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hj).ne']

end Planar.OS
