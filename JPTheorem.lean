import JPConverge
import QPCounter

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

theorem strict_weight (h : Rate r β) (hn : 0 < n) (hi : i < (r-1)*n) :
    weight r β n i ∈ Ioo (0:ℝ) 1 := by
  refine ⟨(weight_good h hn i).1,?_⟩
  have hr := h.r_large
  have h' : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<r by omega))
  have ht := (Nat.div_lt_iff_lt_mul (show 0 < r-1 by omega)).mpr
    (by rw [Nat.mul_comm];exact hi : i < n*(r-1))
  have hs : 2*((i/(r-1):ℕ):ℝ)+1 < 2*n := by
    exact_mod_cast (show 2*(i/(r-1))+1 < 2*n by omega)
  have hh : JH.δ n * (2*((i/(r-1):ℕ):ℝ)+1)/n < 2 :=
    (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      ((mul_lt_of_lt_one_left (by positivity) (JH.δ_mem hn).2).trans hs)
  rw [weight,if_pos hi]
  exact (div_lt_one h').mpr (by linarith [h.upper])

/-- The manuscript's own interleaving and half-normal limit. -/
theorem original (h : Rate r β) :
    ∃ (p : Family) (g : Series (path r β) p) (C : ℝ),
      PL.LC (path r β) ∧
      (∀ m : ℕ, ∀ ι : Fin m ↪ ℕ, (path r β).map (fun x i => x (ι i)) ≪ volume) ∧
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A → (path r β).map A ≪ volume) ∧
      0 < C ∧ (∀ n : ℕ, 0 < n → |varN (path r β) p n - β*n| ≤ C * Real.sqrt n) ∧
      Tendsto (fun n => varN (path r β) p n / n) atTop (𝓝 β) ∧
      StrictMono (endAt r) ∧
      (∀ j, 0 < endAt r j ∧ varN (path r β) p (endAt r j) = β*endAt r j) ∧
      Tendsto (g.normalized ∘ endAt r) atTop (𝓝 (asProb (limit r β) lim_prob)) ∧
      (∀ m s : ℝ, limit r β ≠ QE.normal.map (fun x => m+s*x)) ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧
        limit r β = volume.withDensity (fun t => ENNReal.ofReal (f t))) ∧
      ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) ∧
      (∃ t δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, QC.Phi t + δ <
        (laws (path r β) p (endAt r j)).real (Iic t)) ∧
      (v' r β)^3*skew < 0 ∧ Moments (limit r β) (fun x => x) 1 ((v' r β)^3*skew) ∧
      Tendsto (fun j => ∫ x, x^3 ∂laws (path r β) p (endAt r j))
        atTop (𝓝 ((v' r β)^3*skew)) ∧
      ¬Tendsto (fun n => thirdN (path r β) p n / (Real.sqrt n)^3) atTop (𝓝 0) := by
  obtain ⟨p,C,g,hC,hv⟩ := build_series h
  have hm := JH.limit_moments (u' r β) (v' r β)
  rw [normalized h] at hm
  refine ⟨p,g,C,g.lc,g.projections,g.linear_ac,hC,hv,ratio hv,end_strict h,
    fun j => ⟨end_pos h j,(endpoint h g j).1⟩,weak_limit h g,
    JH.limit_nongaussian _ (v_pos h), JH.continuous_density (u_mem h).1 _,fail_clt h g,?_,
    mul_neg_of_pos_of_neg (pow_pos (v_pos h) 3) JH.third_limit_neg,
    hm,third_moments h g,not_small h g⟩
  obtain ⟨t,ht⟩ := JH.gap (u_mem h) (v_pos h)
  change QC.Phi t < (limit r β).real (Iic t) at ht
  obtain ⟨x,hl,hu⟩ := exists_between ht
  exact ⟨t,x-QC.Phi t,sub_pos.mpr hl,by
    rw [add_sub_cancel]
    exact (cdf_limit h g t).eventually (lt_mem_nhds hu)⟩

end Planar.JP
