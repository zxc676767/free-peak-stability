import OWShift
import OQEnvelope
import OPPower

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension OP NJ
variable {n : ℕ} {K S T L : Set (Space n)} {a α β r R ε : ℝ}
  {U V W : ℕ → Set (Space n)} {A B : ℕ → ℝ}


abbrev radial (K : Set (Space n)) (w : Dir n) := reach K w.1

private theorem on_edge (hk : PR.Solid K) (hz : 0∈interior K) (w : Dir n) :
    0<radial K w ∧ radial K w • w.1 ∈ K ∧ radial K w • w.1 ∉ interior K := by
  obtain ⟨hp,hm⟩ := ray hk hz (dir_nz w)
  have hf : radial K w • w.1∈frontier K := by
    rw [←gauge_eq_one_iff_mem_frontier hk.convex (mem_interior_iff_mem_nhds.mp hz),
      gauge_smul_of_nonneg hp.le,smul_eq_mul,reach,
      inv_mul_cancel₀ (gauge_good hk hz (dir_nz w)).ne']
  exact ⟨hp,hm,hf.2⟩

private theorem ray_centers (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hU : OQ.Near K U) :
    ∀ᶠ j in atTop, 0∈interior (U j) :=
  (MD.inside hk.compact hk.nonempty hu hU isCompact_singleton (singleton_subset_iff.mpr hz)).mono
    fun _ hj => hj (mem_singleton 0)

set_option maxHeartbeats 800000 in
/-- Uniform convergence at every direction, with a common reference
origin, even before passing to spherical measure. -/
theorem radial_near (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hU : OQ.Near K U) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ w : Dir n, |radial (U j) w-radial K w|≤ε := by
  obtain ⟨m,hm,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨M,hM⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := |M|+1
  have hp : 0<D := by unfold D;positivity
  let η := min (m/2) ((ε/D)/(2/m))
  have hη : 0<η := by unfold η; positivity
  have hle : (η*(2/m))*D ≤ ε :=
    (le_div_iff₀ hp).mp ((le_div_iff₀ (by positivity : 0 < 2/m)).mp (min_le_right _ _))
  filter_upwards [Tendsto.eventually_lt_const hη hU,ray_centers hk hz hu hU] with j hj hj'
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty
    (hu j).nonempty hk.compact.isBounded (hu j).compact.isBounded
  have h₁ : KY.Near K (U j) η := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj hf
    exact ⟨y,hy,hxy.le⟩
  have h₂ : KY.Near (U j) K η := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hj hf
    exact ⟨x,hx,by rw [dist_comm];exact hxy.le⟩
  intro w
  have hy := on_edge hk hz w
  have hy' := on_edge (hu j) hj' w
  have hyM : radial K w ≤ D := by
    have hm' := hM _ hy.2.1
    simp only [id_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hy.1,
      norm_eq_of_mem_sphere,mul_one] at hm'
    exact hm'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact (KY.radius_error h₁ h₂ hm hη.le (min_le_left _ _) hb hk.convex hz
    (hu j).convex hj' hy.1 hy.2.1 hy.2.2 hy'.1 hy'.2.1 hy'.2.2 hyM).trans hle

theorem radial_gap_nonneg (hs : PR.Solid S) (ht : PR.Solid T) (hl : PR.Solid L)
    (hs' : 0∈interior S) (ht' : 0∈interior T) (hl' : 0∈interior L)
    (ha : 0<α) (ha' : α≤1) (hb : 0≤β) (hc : ON.segment S (β • L) α ⊆ T)
    (w : Dir n) : 0≤OW.gap α β (radial S) (radial T) (radial L) w := by
  have hx := on_edge hs hs' w
  have hy := on_edge hl hl' w
  let d := (1-α)*radial S w+α*(β*radial L w)
  have hd : 0≤d := add_nonneg (mul_nonneg (sub_nonneg.mpr ha') hx.1.le)
    (mul_nonneg ha.le (mul_nonneg hb hy.1.le))
  have hm : d • w.1 ∈ T := by
    apply hc
    unfold d
    rw [add_smul,mul_smul,mul_smul,mul_smul]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx.2.1)
      (Set.smul_mem_smul_set (Set.smul_mem_smul_set hy.2.1))
  have hg := gauge_le_one_of_mem hm
  rw [gauge_smul_of_nonneg hd,smul_eq_mul] at hg
  have he : d ≤ radial T w := by
    rw [radial,reach,←one_div]
    exact (le_div_iff₀ (gauge_good ht ht' (dir_nz w))).mpr hg
  unfold OW.gap
  apply sub_nonneg.mpr
  rw [←sub_le_iff_le_add',le_div_iff₀ ha]
  unfold d at he
  linarith only [he]

set_option maxHeartbeats 1000000 in

theorem propagation_rays (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) (hw : ∀ j, PR.Solid (W j))
    (hU : OQ.Near K U) (hV : OQ.Near K V) (hW : OQ.Near K W)
    (ha : 0<a) (hA : ∀ᶠ j in atTop, a≤A j ∧ A j≤1)
    (hB : Tendsto B atTop (𝓝 1))
    (hc : ∀ᶠ j in atTop, ON.segment (U j) (B j • W j) (A j) ⊆ V j) :
    ∃ r>0, ∃ R>0,
      (∀ᶠ j in atTop, ∀ w : Dir n, |radial (W j) w|≤R) ∧
      ∀ ε>0, ∀ᶠ j in atTop, ∀ w : Dir n,
        r≤radial (U j) w ∧ radial (U j) w≤R ∧ 0<radial (V j) w ∧
        |radial (V j) w-radial (U j) w|≤a*r ∧ r≤B j*radial (W j) w ∧
        0≤OW.gap (A j) (B j) (radial (U j)) (radial (V j)) (radial (W j)) w ∧
        OW.gap (A j) (B j) (radial (U j)) (radial (V j)) (radial (W j)) w≤ε := by
  obtain ⟨m,hm,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let r := m/2
  have hr : 0<r := half_pos hm
  have hlow (w : Dir n) : 2*r≤radial K w := by
    rw [show 2*r=m by unfold r;ring]
    exact sphere_lower hk hz hm hb w
  have hrad : Continuous (radial K) :=
    ((continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp hz)).comp
      continuous_subtype_val).inv₀ (fun w => (gauge_good hk hz (dir_nz w)).ne')
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hrad.continuousOn
  let R := |M|+1
  have hR : 0<R := by unfold R; positivity
  have hbd (S : ℕ → Set (Space n)) (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S) :
      ∀ᶠ j in atTop, ∀ w, |radial (S j) w|≤R := by
    filter_upwards [radial_near hk hz hs hS zero_lt_one] with j hj
    intro w
    have he : |radial K w|≤|M| := by
      rw [←Real.norm_eq_abs]
      exact (hM w (mem_univ _)).trans (le_abs_self _)
    have h := abs_add_le (radial K w) (radial (S j) w-radial K w)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add he (hj w))
  have hwb := hbd W hw hW
  refine ⟨r,hr,R,hR,hwb,?_⟩
  intro ε he
  let η := min (r/2) (min (a*r/2) (min (ε/6) (ε*a/4)))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ : η≤r/2 ∧ η≤a*r/2 ∧ η≤ε/6 ∧ η≤ε*a/4 := by
    simpa only [le_min_iff] using (show η≤min (r/2) (min (a*r/2) (min (ε/6) (ε*a/4))) from le_rfl)
  have hbeta := Metric.tendsto_nhds.mp hB (η/R) (div_pos hη hR)
  filter_upwards [ray_centers hk hz hu hU,ray_centers hk hz hv hV,ray_centers hk hz hw hW,
    radial_near hk hz hu hU hη,radial_near hk hz hv hV hη,radial_near hk hz hw hW hη,
    hbd U hu hU,hwb,hA,hB.eventually_const_lt zero_lt_one,hbeta,hc]
    with j hj₁ hj₂ hj₃ h₅ h₆ h₇ h₈ h₉ hj hb' hβ hj'
  intro w
  have hu' := abs_le.mp (h₅ w)
  have hv' := abs_le.mp (h₆ w)
  have hw' := abs_le.mp (h₇ w)
  have hbw : |B j*radial (W j) w-radial (W j) w|≤η := by
    rw [Real.dist_eq] at hβ
    rw [←sub_one_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₉ w) (abs_nonneg _)).trans
      ((lt_div_iff₀ hR).mp hβ).le
  have ht := (abs_le.mp hbw).1
  refine ⟨by linarith only [hu'.1,hlow w,h₁,hr],(le_abs_self _).trans (h₈ w),
    (on_edge (hv j) hj₂ w).1,abs_le.mpr ⟨by linarith only [h₂,hu'.2,hv'.1],
      by linarith only [h₂,hu'.1,hv'.2]⟩,
    by linarith only [hw'.1,ht,hlow w,h₁],
    radial_gap_nonneg (hu j) (hv j) (hw j) hj₁ hj₂ hj₃
      (ha.trans_le hj.1) hj.2 hb'.le hj' w,?_⟩
  have hdiv : (radial (V j) w-radial (U j) w)/A j ≤ ε/2 := by
    rw [div_le_iff₀ (ha.trans_le hj.1)]
    linarith only [hu'.1,hv'.2,h₄,mul_le_mul_of_nonneg_left hj.1 he.le]
  unfold OW.gap
  linarith only [ht,hu'.2,hw'.1,hdiv,h₃]

end Planar.OT
