import VFreeCap
import VFreeTV
import VFreeLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Free
open BP Ref ND Dimension
variable {n : ℕ} {s c d R : ℝ} {f g : Space n → ℝ}
  {z : Space n} {K : Set (Space n)}


theorem Approx.bounds (h : Approx s c f g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hc : c ∈ BP.interval (-s)) :
    lost n s c*(1-top n s c) ≤ BL.tv f g ∧ BL.tv f g ≤ lost n s c := by
  have hr : 0 < 1-lost n s c := (Flat.ratio_density hs (MT.time_pos hc)).1
  have hr' : 1-lost n s c ≤ 1 := sub_le_self _ (Flat.small_nonneg hs _)
  have ht := tv_cap h.src h.law hr hr' h.clip
  rwa [sub_sub_cancel,top_mass h.src hn hc.1.le h.profile] at ht

theorem Approx.gauge (h : Approx s c f g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ M g * volume.real K * moment n (T s) 0 = 1 ∧
      g = TD.gauge s (M g) K z :=
  (TD.gauges hn hs h.law.M_eq.1).mp ⟨h.law,rfl,h.mean⟩

variable {F G : ℝ → Space n → ℝ}

/-- Exact leading constant for this explicit comparison, without asserting its optimality. -/
theorem approx_limit (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c)) :
    Tendsto (fun c => BL.tv (F c) (G c)/c^(n+1)) (𝓝[>] 0)
      (𝓝 ((1 / moment n (T s) 0) / ((n:ℝ)+1))) := by
  apply bounds_limit hn hs
  filter_upwards [h,Flat.small_param s] with c h' hc
  exact h'.bounds hn hs hc

theorem approx_error (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c)) :
    Tendsto (fun c => BL.tv (F c) (G c)/errorV s (F c)) (𝓝[>] 0)
      (𝓝 (((1 / moment n (T s) 0) / ((n:ℝ)+1)) / coeff n s)) := by
  apply ((approx_limit hn hs h).div (flat_limit hn hs).2.1 (coeff_pos hn hs).ne').congr'
  filter_upwards [h,self_mem_nhdsWithin] with c h' hc
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_pos hc (n+1)).ne',errorV,
    (BL.moments h'.src hn hs h'.profile).2,gap]

theorem examples (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) {m : ℝ} (hm : 0 < m) :
    ∃ F G : ℝ → Space n → ℝ,
      ∀ᶠ c in 𝓝[>] (0:ℝ), Approx s c (F c) (G c) ∧ M (F c) = m := by
  have hx (c : ℝ) : ∃ f g : Space n → ℝ,
      c ∈ BP.interval (-s) → Approx s c f g ∧ M f = m := by
    by_cases hc : c ∈ BP.interval (-s)
    · obtain ⟨f,hf,hM,hp,_⟩ := BL.realize hn hs hm (high_arc s hc.1.le)
      obtain ⟨g,hg⟩ := exists_approx hf hn hs hc hp
      exact ⟨f,g,fun _ => ⟨hg,hM⟩⟩
    exact ⟨0,0,fun hh => (hc hh).elim⟩
  choose F G hFG using hx
  exact ⟨F,G,(Flat.small_param s).mono hFG⟩

theorem log_example (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    ∃ F G : ℝ → Space n → ℝ,
      (∀ᶠ c in 𝓝[>] (0:ℝ), Approx 0 c (F c) (G c) ∧ M (F c) = m) ∧
      Tendsto (fun c => BL.tv (F c) (G c)/c^(n+1)) (𝓝[>] 0)
        (𝓝 (1/((n+1).factorial:ℝ))) ∧
      Tendsto (fun c => BL.tv (F c) (G c)/((n:ℝ)-BL.variance (F c))) (𝓝[>] 0)
        (𝓝 (1/((n:ℝ)*(n+1)))) := by
  obtain ⟨F,G,h⟩ := examples hn (s:=0) (by simp) hm
  have hh : ∀ᶠ c in 𝓝[>] (0:ℝ), Approx 0 c (F c) (G c) := h.mono (fun _ h' => h'.1)
  have ha := approx_limit hn (by simp) hh
  have hb := approx_error hn (by simp) hh
  rw [BL.linear_moment] at ha hb
  rw [coeff_log hn] at hb
  have hf : n.factorial = n*(n-1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  refine ⟨F,G,h,?_,?_⟩
  · rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm,← div_div]
    exact ha
  simp only [errorV_log] at hb
  rw [show ((1 / (n.factorial:ℝ)) / ((n:ℝ)+1)) / (1/((n-1).factorial:ℝ)) =
      1/((n:ℝ)*(n+1)) by rw [hf,Nat.cast_mul];field_simp;ring] at hb
  exact hb

end Planar.V.Free
