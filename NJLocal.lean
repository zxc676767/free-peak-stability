import NJStrong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

theorem restriction_dist {u v : Velocity n} {f g : Space n → Space n}
    (hs : MeasurableSet S) (hu : u =ᵐ[volume] S.indicator f)
    (hv : v =ᵐ[volume] S.indicator g) :
    dist u v ^ 2 = ∫ x in S, ‖f x-g x‖^2 := by
  rw [lp_dist_sq,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]
  by_cases h : x∈S <;> simp [h]

theorem Family.local_limit (h : Family K U H V P D)
    (hs : IsCompact S) (hn : S.Nonempty) (hi : S ⊆ _root_.interior K) :
    Tendsto (fun j => ∫ x in S, diff (H j) V x) atTop (𝓝 0) := by
  choose f _ hf using fun j => velocity_exists hs (h.lip j).continuous le_rfl
  have hiV := (Lp.memLp V).indicator hs.measurableSet
  let v : Velocity n := hiV.toLp _
  have hv : v =ᵐ[volume] S.indicator V := hiV.coeFn_toLp
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp
      ((h.interior hs hn hi).eventually (gt_mem_nhds (by positivity : 0<ε^2)))
    refine ⟨N,fun i hi' j hj => (sq_lt_sq₀ dist_nonneg he.le).mp ?_⟩
    rw [restriction_dist hs.measurableSet (hf i) (hf j)]
    exact hN i j hi' hj
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete hc
  have hh (Z : Velocity n) : Tendsto (fun j => ⟪f j,Z⟫) atTop (𝓝 ⟪v,Z⟫) := by
    have hiZ := (Lp.memLp Z).indicator hs.measurableSet
    let Y : Velocity n := hiZ.toLp _
    have hy : Y =ᵐ[volume] S.indicator Z := hiZ.coeFn_toLp
    have he (g : Space n → Space n) :
        (fun x => ⟪g x,Y x⟫) =ᵐ[volume] S.indicator (fun x => ⟪g x,Z x⟫) := by
      filter_upwards [hy] with x hx
      rw [hx]
      by_cases ht : x ∈ S <;> simp [ht]
    rw [velocity_test hs.measurableSet hv,
      ← integral_indicator hs.measurableSet,← integral_congr_ae (he V)]
    refine (h.weak Y).congr' ?_
    filter_upwards [h.capture hs hi] with j hj
    rw [velocity_test hs.measurableSet (hf j),
      integral_congr_ae (ae_restrict_of_ae (s:=U j) (he (H j))),
      setIntegral_indicator hs.measurableSet,inter_eq_right.mpr hj]
  have hw : W = v := by
    have he (Z) := tendsto_nhds_unique
      (hW.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=Z))) (hh Z)
    have hzero := he (W-v)
    rw [← sub_eq_zero,← inner_sub_left,real_inner_self_eq_norm_sq] at hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  rw [hw] at hW
  have hd : Tendsto (fun j => dist (f j) v^2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hW).pow 2)
  exact hd.congr' (Eventually.of_forall fun j => restriction_dist hs.measurableSet (hf j) hv)

end Planar.NJ

