import NJCauchy
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

theorem Family.interior (h : Family K U H V P D)
    (hs : IsCompact S) (hn : S.Nonempty) (hi : S ⊆ interior K) :
    Tendsto (fun q : ℕ × ℕ => ∫ x in S, ‖H q.1 x-H q.2 x‖^2) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hs'⟩ := hs.exists_cthickening_subset_open isOpen_interior hi
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht : Tendsto (fun r : ℝ => 3*(r^2*D+ε/6+r^2*D)) (𝓝[>] 0) (𝓝 (ε/2)) := by
    have hc : Continuous (fun r : ℝ => 3*(r^2*D+ε/6+r^2*D)) := by fun_prop
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul,zero_add,add_zero,
      show 3*(ε/6) = ε/2 by ring] using hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have htmp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<δ ∧ 3*(r^2*D+ε/6+r^2*D)<ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      ht.eventually (gt_mem_nhds (half_lt_self he))] with r hr hr' hu
    exact ⟨hr,hr',hu⟩
  obtain ⟨r,hr,hr',hu⟩ := htmp.exists
  have hp : 0<r := hr
  have hc := (cthickening_mono (show r≤δ from (show r<δ from hr').le) S).trans hs'
  have hw := h.capture hs.cthickening hc
  filter_upwards [top1.eventually hw,top2.eventually hw,(h.mean_cauchy hp hs hn hc).eventually
    (gt_mem_nhds (by positivity : 0<ε/6))] with q hq hq' hq''
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  let A (j : ℕ) (x : Space n) := ‖mean r (H j) x-H j x‖^2
  let B (x : Space n) := ‖mean r (H q.1) x-mean r (H q.2) x‖^2
  have ha (j) : IntegrableOn (A j) S := (((mean_c r (h.lip j)).sub
      (h.lip j).continuous).norm.pow 2).continuousOn.integrableOn_compact hs
  have hb : IntegrableOn B S := (((mean_c r (h.lip q.1)).sub
      (mean_c r (h.lip q.2))).norm.pow 2).continuousOn.integrableOn_compact hs
  have hd (j) (hj : cthickening r S ⊆ U j) : (∫ x in S, A j x) ≤ r^2*D :=
    (approximation hp (h.lip j) hs (h.solid j).compact hj).trans
      (mul_le_mul_of_nonneg_left (h.bd j) (sq_nonneg _))
  have hv : (∫ x in S, ‖H q.1 x-H q.2 x‖^2) ≤
      ∫ x in S, 3*(A q.1 x+B x+A q.2 x) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((((ha q.1).integrable.add hb).add (ha q.2)).const_mul _)
      (Eventually.of_forall fun x => tri_sq _ (mean r (H q.1) x) (mean r (H q.2) x) _)
  rw [integral_const_mul,integral_add (f:=fun x => A q.1 x+B x) ((ha q.1).integrable.add hb) (ha q.2),
    integral_add (ha q.1) hb] at hv
  exact hv.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hd _ hq) (le_of_lt hq'')) (hd _ hq')) (by norm_num : (0:ℝ)≤3)).trans_lt hu)

end Planar.NJ

