import LDTrialL1

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K : Profile μ} {G H F : ℕ → Profile μ}
    {δ a : ℕ → ℝ} {b : ℕ → E} {A B : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem close_bounded (hG : closeTo K G) :
    ∃ M > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ (G j).body, ‖x‖ ≤ M := by
  obtain ⟨B,hB⟩ := K.hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  unfold closeTo at hG
  filter_upwards [hG.eventually_lt_const zero_lt_one] with j hj
  intro x hx
  have hf := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded K.nonempty
    (G j).nonempty K.hk.isBounded (G j).hk.isBounded
  obtain ⟨y,hy,hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hj hf
  have hu : ‖y‖ ≤ B := hB _ hy
  have ht := norm_sub_norm_le x y
  rw [dist_comm,dist_eq_norm] at hxy
  linarith only [hxy,ht,hu,le_abs_self B]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem trial_near (hG : closeTo K G)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hh : ∀ᶠ j in atTop, Trial (G j) (H j) (δ j) (a j) (b j)) :
    closeTo K H ∧ (∀ᶠ j in atTop, 0 ≤ 1+δ j*a j ∧
      Trial (G j) (H j) (δ j) (a j) (b j)) := by
  obtain ⟨M,hM,hm⟩ := close_bounded hG
  have hA : 0 ≤ A := by
    obtain ⟨j,hj⟩ := hB.exists
    exact (norm_nonneg _).trans hj.1
  have hα : IsBoundedUnder (· ≤ ·) atTop (norm ∘ a) := by
    refine ⟨A,show ∀ᶠ j in atTop, ‖a j‖ ≤ A from ?_⟩
    simpa [Real.norm_eq_abs] using hB.mono (fun _ h => h.2)
  constructor
  · unfold closeTo at hG ⊢
    have ht := hG.add (hd.mul_const (A+A*M))
    rw [zero_mul,add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => hausdorffDist_nonneg) ?_
    filter_upwards [hB,hm,hh] with j hj hM' hh'
    have hpos := hδ j
    have he (x : E) (hx : x ∈ (G j).body) :
        dist (δ j • b j + (1+δ j*a j) • x) x ≤ δ j*(A+A*M) := by
      rw [dist_eq_norm,add_smul,one_smul,add_sub_assoc,add_sub_cancel_left,mul_smul,
        ← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      refine (norm_add_le _ _).trans (add_le_add hj.1 ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hj.2 (hM' x hx) (norm_nonneg _) hA
    have hf := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded K.nonempty
      (G j).nonempty K.hk.isBounded (G j).hk.isBounded
    refine (hausdorffDist_triangle (u:=(H j).body) hf).trans (add_le_add le_rfl ?_)
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · intro x hx
      exact ⟨_,hh'.symm ▸ (show _ ∈ (fun y => δ j • b j + (1+δ j*a j) • y) ''
        (G j).body from ⟨x,hx,rfl⟩),by rw [dist_comm];exact he x hx⟩
    intro x hx
    rw [hh'] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,hy,he y hy⟩
  filter_upwards [hh,(hd.zero_mul_isBoundedUnder_le hα).eventually_const_lt
    (show (-1:ℝ)<0 by norm_num)] with j hj h
  exact ⟨by linarith only [h],hj⟩

end Planar.LD

