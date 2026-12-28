import FLTradeLower
import FLTradeCont

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

variable {m : ℝ} {F G : ℝ → Space n → ℝ}

theorem sharp_path (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c)) :
    Tendsto (fun c => FP.dist s (F c) / (V.dist n s c)^(n+1))
      (𝓝[>] (0:ℝ)) (𝓝 (trade n s)) := by
  have ht := (flat_limit_free hn hs h).div ((flat_limit hn hs).2.2.pow (n+1))
    (pow_pos (peak_pos hn hs) (n+1)).ne'
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [Pi.div_apply,div_pow,div_div_div_cancel_right₀ (pow_pos hc (n+1)).ne']

theorem sharp_upper (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m) (ha : trade n s < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      TD.dist s f = ε ∧ FP.dist s f < a*ε^(n+1) := by
  obtain ⟨F,G,hFG⟩ := examples hn hs hm
  have ht := sharp_path hn hs (F:=F) (G:=G) (hFG.mono fun _ h => h.1)
  have hp := (flat_limit hn hs).2.2.eventually (eventually_gt_nhds (peak_pos hn hs))
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht.eventually (eventually_lt_nhds ha)).and (hFG.and hp))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (show 0 < d from hd) one_pos)
  have hb₀ : 0 < V.dist n s b / b := (hd' (show b ∈ Ioo 0 d from
    ⟨hb,hb'.trans_le (min_le_left _ _)⟩)).2.2
  have hb₁ : 0 < V.dist n s b := by
    have h := (lt_div_iff₀ hb).mp hb₀
    simpa using h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds hb₁)] with ε hε he
  have hε' : 0 < ε := hε
  have hs₀ : V.dist n s 0 = 0 := by simp [V.dist,V.tv,V.ref]
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc hb.le
    ((fixed_cont hs).mono (Icc_subset_Icc_right (hb'.trans_le (min_le_right _ _)).le))
    (show ε ∈ Icc (V.dist n s 0) (V.dist n s b) by
      rw [hs₀];exact ⟨hε'.le,(show ε < V.dist n s b from he).le⟩)
  have hc' : c ∈ Ioo 0 d := by
    refine ⟨lt_of_le_of_ne hc.1 ?_,hc.2.trans_lt (hb'.trans_le (min_le_left _ _))⟩
    rintro rfl
    exact hε'.ne (hs₀.symm.trans heq)
  obtain ⟨h₁,⟨h₂,h₃⟩,_⟩ := hd' hc'
  refine ⟨F c,h₂.src,h₃,(flat_dist h₂.src hn hs h₂.profile).trans heq,?_⟩
  apply (div_lt_iff₀ (pow_pos hε' _)).mp
  rw [← heq]
  exact h₁

end Planar.FL

