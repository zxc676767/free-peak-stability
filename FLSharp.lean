import FLBound

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

variable {F G : ℝ → Space n → ℝ} {m : ℝ}

theorem flat_limit_free (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c)) :
    Tendsto (fun c => FP.dist s (F c)/c^(n+1)) (𝓝[>] 0)
      (𝓝 ((1 / moment n (T s) 0) / ((n:ℝ)+1))) := by
  have hu := lost_limit n s
  have hl := hu.mul ((correction_zero hn s).const_sub 1)
  rw [sub_zero,mul_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h,Flat.small_param s,is_small n s] with c hc hd he
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (distance_bounds hn hs hd hc he).1 (pow_pos hd.1 _).le
  filter_upwards [h,Flat.small_param s,is_small n s] with c hc hd he
  exact div_le_div_of_nonneg_right (distance_bounds hn hs hd hc he).2 (pow_pos hd.1 _).le

theorem flat_error_free (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c)) :
    Tendsto (fun c => FP.dist s (F c)/errorV s (F c)) (𝓝[>] 0)
      (𝓝 (((1 / moment n (T s) 0) / ((n:ℝ)+1)) / coeff n s)) := by
  apply ((flat_limit_free hn hs h).div (flat_limit hn hs).2.1 (coeff_pos hn hs).ne').congr'
  filter_upwards [h,self_mem_nhdsWithin] with c h' hc
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_pos hc (n+1)).ne',errorV,
    (BL.moments h'.src hn hs h'.profile).2,gap]

theorem realizing (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a < ((1 / moment n (T s) 0) / ((n:ℝ)+1)) / coeff n s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      errorV s f = ε ∧ a < FP.dist s f / ε := by
  obtain ⟨F,G,hFG⟩ := examples hn hs hm
  have ht := flat_error_free hn hs (F:=F) (G:=G) (hFG.mono fun _ h => h.1)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht.eventually (eventually_gt_nhds ha)).and hFG)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds (gap_pos hn hs hb))] with ε hε he
  have hp : 0 < ε := hε
  have hl : ε < gap n s b := he
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc hb.le
    ((gap_continuous hs).mono (Icc_subset_Ici_self (a:=0) (b:=b)))
    (show ε ∈ Icc (gap n s 0) (gap n s b) by rw [gap_zero hs];exact ⟨hp.le,hl.le⟩)
  have hc' : c ∈ Ioo 0 b := by
    refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
    · rintro rfl
      rw [gap_zero hs] at heq
      exact hp.ne heq
    rintro rfl
    exact hl.ne heq.symm
  obtain ⟨h₁,h₂,h₃⟩ := hb' hc'
  have hx : errorV s (F c) = ε := by
    rw [errorV,(BL.moments h₂.src hn hs h₂.profile).2]
    exact heq
  exact ⟨F c,h₂.src,h₃,hx,by rw [← hx];exact h₁⟩

theorem realizing_log (hm : 0 < m) (ha : a < 1/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space 1 → ℝ, Law 0 f ∧ M f = m ∧
      errorV 0 f = ε ∧ a < FP.dist 0 f / ε := by
  apply realizing one_pos (by norm_num) hm
  rw [BL.linear_moment,coeff_log one_pos]
  norm_num
  exact ha

end Planar.FL

