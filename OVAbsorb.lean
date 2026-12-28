import OVBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}


theorem absorb {u M P I E J Z : ℝ} (hu : 0<u) (hp : 0≤P) (hi : 0≤I)
    (h : I ≤ ((M+P*(2*(E+J)))/u)*(d/2)^2)
    (hw : d^2*E ≤ 2*d^2*Z+2*(u/(2*(P+1)))*I) (hz : Z≤1) :
    I ≤ ((2*(M+P*(2*(2+J))))/u)*(d/2)^2 := by
  have hl : P*(u/(2*(P+1)))≤u/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [div_mul_eq_mul_div,le_div_iff₀ hu] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left hw hp,mul_le_mul_of_nonneg_right hl hi,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hp (sq_nonneg d))]

variable [Nontrivial (Space n)]

omit [Nontrivial (Space n)] in
theorem nonneg_budget (h : Pair A B C) : 0≤budget A B C :=
  integral_nonneg_of_ae ((sphere_touch h.c h.c0).mono fun _ ht => loss_pos h ht)

theorem quadratic (hn : 0<n) (hx : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ j, PR.Solid (U j)) (ht : ∀ j, PR.Solid (V j)) (hc : ∀ j, PR.Solid (L j))
    (hs' : ∀ j, volume.real (U j)=1) (ht' : ∀ j, volume.real (V j)=1)
    (hS : Near K U) (hT : Near K V) (hC : Near K L)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hv : ∀ j, volume.real (L j)-1 ≤ D*(δ j/2)^2) (hf : MemLp F 2 (σ n))
    (hd : ∀ j, 0<δ j)
    (hl : Tendsto (fun j => radialError (U j) (V j) (L j) (δ j) F) atTop (𝓝 0)) :
    ∃ M>0, ∀ᶠ j in atTop, budget (U j) (V j) (L j) ≤ M*(δ j/2)^2 := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  obtain ⟨B,hB⟩ := hx.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := |B|+1
  have hR : 0<R := by unfold R; positivity
  let P := R^n*(2*penalty n)
  have hP : 0≤P := mul_nonneg (pow_nonneg hR.le _) (mul_nonneg (by norm_num) (penalty_nn n))
  let c := (2*(2*(n:ℝ)*D+P*(2*(2+∫ ω, F ω^2 ∂σ n))))/r^n
  refine ⟨|c|+1,by positivity,?_⟩
  have h₁ := MD.inside hx.compact hx.nonempty hs hS (isCompact_closedBall _ _) hr'
  have h₂ := MD.inside hx.compact hx.nonempty ht hT (isCompact_closedBall _ _) hr'
  have h₃ := MD.inside hx.compact hx.nonempty hc hC (isCompact_closedBall _ _) hr'
  have hl' := small hx hz hp hS hT hC (by positivity : 0<r^n/(2*(P+1)))
  filter_upwards [h₁,h₂,h₃,hp,hl.eventually_lt_const zero_lt_one,hl',
    Tendsto.eventually_lt_const zero_lt_one hC] with j ha hb hj h hℓ hm hdist
  have ho : L j ⊆ closedBall 0 R := by
    intro y hy
    have hw := hausdorffEdist_ne_top_of_nonempty_of_bounded hx.nonempty (hc j).nonempty
      hx.compact.isBounded (hc j).compact.isBounded
    obtain ⟨x,hx',hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hdist hw
    rw [mem_closedBall]
    have hq := dist_triangle y x 0
    rw [dist_zero_right x,dist_comm y x] at hq
    exact hq.trans ((add_le_add hxy.le ((hB x hx').trans (le_abs_self _))).trans_eq (add_comm ..))
  have hbill := support_bound hn h hr (ha.trans interior_subset)
    (hb.trans interior_subset) (hj.trans interior_subset) hR ho (hs' j) (ht' j)
    (hv j) (hd j) (good_two hf)
  exact (absorb (pow_pos hr n) hP (nonneg_budget h) hbill (compare h (hd j) hf hm).1 hℓ.le).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg _))

end Planar.OV
