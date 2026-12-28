import NDProfile

/-! The normalized positive height under uniform sampling on the positive
set. All probabilities and endpoints include possible mass at height one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}

def D (s : ℝ) (f : Space n → ℝ) (t : ℝ) := (law s f).real (Ici t) ^ (1/(n:ℝ))

theorem D_nonneg (s : ℝ) (f : Space n → ℝ) (t : ℝ) : 0 ≤ D s f t :=
  Real.rpow_nonneg measureReal_nonneg _

theorem D_pow (hn : 0 < n) (s : ℝ) (f : Space n → ℝ) (t : ℝ) :
    (D s f t)^n = (law s f).real (Ici t) := by
  rw [D,one_div,Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']

theorem Density.D_antitone (h : Density s f) (hs : 0 < s) : Antitone (D s f) := by
  haveI := h.prob hs
  intro x y hxy
  exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (Ici_subset_Ici.mpr hxy))
    (by positivity)

theorem Density.D_upper (h : Density s f) (hs : 0 < s) (t : ℝ) : D s f t ≤ 1 := by
  haveI := h.prob hs
  exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)

theorem Density.D_lower (h : Density s f) (hs : 0 < s) (hn : 0 < n)
    (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ≤ D s f t := by
  apply (pow_le_pow_iff_left₀ (sub_nonneg.mpr ht.2.le) (D_nonneg _ _ _) hn.ne').mp
  rw [D_pow hn]
  exact (h.tail hs ht).1

theorem Density.D_zero (h : Density s f) (hs : 0 < s) : D s f 0 = 1 := by
  haveI := h.prob hs
  have he : (Ici (0:ℝ)) =ᵐ[law s f] univ := by
    filter_upwards [h.support hs] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => hx.1.le⟩
  rw [D,measureReal_congr he,measureReal_univ_eq_one,Real.one_rpow]

theorem Density.D_right_zero (h : Density s f) (hs : 0 < s) (hn : 0 < n) :
    Tendsto (D s f) (𝓝[>] 0) (𝓝 1) := by
  have hl : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
    have hp : Tendsto (fun t : ℝ => 1-t) (𝓝 0) (𝓝 (1-(0:ℝ))) :=
      (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1-t)).tendsto 0
    simpa using hp.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall (h.D_upper hs))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with x hx hy
  exact h.D_lower hs hn ⟨hx,hy⟩

theorem Density.D_left_one (h : Density s f) (hs : 0 < s) :
    ∃ z : ℝ, 0 ≤ z ∧ Tendsto (D s f) (𝓝[<] 1) (𝓝 z) :=
  ⟨_,(D_nonneg s f 1).trans ((h.D_antitone hs).le_leftLim le_rfl),
    (h.D_antitone hs).tendsto_leftLim 1⟩

theorem Density.D_tail (h : Density s f) (hs : 0 < s)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (law s f).real (Iio t) ≤ 1-(1-t)^n ∧ 1-(1-t)^n ≤ n*t := by
  haveI := h.prob hs
  rw [← compl_Ici,measureReal_compl measurableSet_Ici,measureReal_univ_eq_one]
  refine ⟨sub_le_sub_left (h.tail hs ht).1 _,?_⟩
  have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith [ht.2]) n
  rw [← sub_eq_add_neg] at hp
  linarith only [hp]

theorem Density.neglog_tail (h : Density s f) (hs : 0 < s) {y : ℝ} (hy : 0 < y) :
    (law s f).real {t | y < -Real.log t} ≤ n*Real.exp (-y) := by
  have he : {t | y < -Real.log t} =ᵐ[law s f] Iio (Real.exp (-y)) := by
    filter_upwards [h.support hs] with x hx
    exact propext (show y < -Real.log x ↔ x < Real.exp (-y) by
      rw [← Real.log_lt_iff_lt_exp hx.1]
      constructor <;> intro h' <;> linarith)
  rw [measureReal_congr he]
  exact (h.tail hs ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)⟩).2

end Planar.Dimension