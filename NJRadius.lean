import NJAlong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable {ω : Dir n}

def center (K : Set (Space n)) (z : Space n) := (fun x => z+x) ⁻¹' K

theorem center_eq (K : Set (Space n)) (z : Space n) :
    center K z = (fun x => -z+x) '' K := by
  ext x
  constructor
  · exact fun hx => ⟨z+x,hx,neg_add_cancel_left z x⟩
  rintro ⟨y,hy,rfl⟩
  change z+(-z+y)∈K
  simpa

theorem center_int (K : Set (Space n)) (z : Space n) :
    interior (center K z) = center (interior K) z :=
  ((Homeomorph.addLeft z).preimage_interior K).symm

theorem center_zero (hz : z∈_root_.interior K) : 0∈_root_.interior (center K z) := by
  rw [center_int,center,mem_preimage,add_zero]
  exact hz

theorem center_compact (hK : PR.Solid K) (z : Space n) : IsCompact (center K z) := by
  rw [center_eq]
  exact hK.compact.image (continuous_const.add continuous_id')

def radius (K : Set (Space n)) (z : Space n) (ω : Dir n) := (gauge (center K z) ω.1)⁻¹

theorem radius_c (hK : PR.Solid K) (hz : z∈_root_.interior K) :
    Continuous (radius K z) :=
  ((continuous_gauge (hK.convex.translate_preimage_right z)
    (mem_interior_iff_mem_nhds.mp (center_zero hz))).comp continuous_subtype_val).inv₀
      fun ω => (LD.gauge_sphere_pos (center_compact hK z) (center_zero hz) ω).ne'

theorem radius_pos (hK : PR.Solid K) (hz : z∈_root_.interior K) (ω : Dir n) :
    0 < radius K z ω :=
  inv_pos.mpr (LD.gauge_sphere_pos (center_compact hK z) (center_zero hz) ω)

theorem ray_interior (hK : PR.Solid K) (hz : z∈_root_.interior K)
    (ht : 0 ≤ t) (ht' : t < radius K z ω) : z+t • ω.1 ∈ interior K := by
  have hc : Convex ℝ (center K z) := hK.convex.translate_preimage_right z
  change t • ω.1 ∈ center (interior K) z
  rw [← center_int,← gauge_lt_one_iff_mem_interior hc
    (mem_interior_iff_mem_nhds.mp (center_zero hz)),gauge_smul_of_nonneg ht,smul_eq_mul]
  rw [radius,← one_div] at ht'
  exact (lt_div_iff₀ (LD.gauge_sphere_pos (center_compact hK z) (center_zero hz) ω)).mp ht'

theorem ray_mem (hK : PR.Solid K) (hz : z∈_root_.interior K) (ω : Dir n)
    (t : ℝ) (ht : t∈Ioc 0 (radius K z ω)) : z+t • ω.1 ∈ K := by
  have hc : Convex ℝ (center K z) := hK.convex.translate_preimage_right z
  rcases ht.2.eq_or_lt with e|e
  · subst t
    have hf : radius K z ω • ω.1 ∈ frontier (center K z) := by
      rw [← gauge_eq_one_iff_mem_frontier hc
        (mem_interior_iff_mem_nhds.mp (center_zero hz)),gauge_smul_of_nonneg
        (radius_pos hK hz ω).le,smul_eq_mul,radius,inv_mul_cancel₀
        (LD.gauge_sphere_pos (center_compact hK z) (center_zero hz) ω).ne']
    exact (center_compact hK z).isClosed.closure_subset hf.1
  exact interior_subset (ray_interior hK hz ht.1.le e)

variable [Nontrivial (Space n)]

def prof (hK : PR.Solid K) (hz : z∈_root_.interior K) : LD.Profile (volume : Measure (Space n)) :=
  LD.ofBody _ (hK.convex.translate_preimage_right z) (center_zero hz) (center_compact hK z)

omit [Nontrivial (Space n)] in
theorem Family.center (h : Family K U H V P D) (hz : z∈_root_.interior K) :
    ∀ᶠ j in atTop, z∈_root_.interior (U j) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  filter_upwards [h.capture (isCompact_closedBall _ _) hb] with j hj
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hr) hj)

omit [Nontrivial (Space n)] in
theorem Family.radii (h : Family K U H V P D) (hz : z∈_root_.interior K) (ht : 0 < τ) :
    ∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, |radius (U j) z ω - radius K z ω| ≤ τ := by
  let J := fun j => if hj : z∈_root_.interior (U j) then prof (h.solid j) hj else prof h.body hz
  have hd : LD.closeTo (prof h.body hz) J := by
    refine h.hd.congr' ?_
    filter_upwards [h.center hz] with j hj
    unfold J
    rw [dif_pos hj]
    change hausdorffDist K (U j) = hausdorffDist (NJ.center K z) (NJ.center (U j) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  filter_upwards [h.center hz,LD.close_uniform hd τ ht] with j hj hu
  unfold J at hu
  rw [dif_pos hj] at hu
  exact hu

end Planar.NJ

