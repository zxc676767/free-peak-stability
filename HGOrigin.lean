import HGTransfer

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

def augment (V : Set (Space n)) := closedConvexHull ℝ (insert 0 V)

theorem subset_augment (V : Set (Space n)) : V ⊆ augment V :=
  (subset_insert _ _).trans subset_closedConvexHull

theorem zero_augment (V : Set (Space n)) : 0 ∈ augment V :=
  subset_closedConvexHull (mem_insert _ _)

theorem augment_solid (hv : PR.Solid V) : PR.Solid (augment V) := by
  obtain ⟨R,hR⟩ := (hv.compact.insert (0:Space n)).isBounded.subset_closedBall 0
  have hc : IsCompact (augment V) :=
    (isCompact_closedBall _ R).of_isClosed_subset isClosed_closedConvexHull
      (closedConvexHull_min hR (convex_closedBall _ _) Metric.isClosed_closedBall)
  exact ⟨hc,convex_closedConvexHull,
    hv.pos.trans_le (measureReal_mono (subset_augment _) hc.measure_lt_top.ne)⟩

theorem augment_mix (hv : PR.Solid V) (hr : 0≤r) (hr' : r≤1)
    (hs : ∀ y ∈ U, r • y ∈ V) :
    ∀ x∈augment V, ∀ y∈V ∩ U, (1-r) • x+(1-(1-r)) • y ∈ V := by
  intro x hx y hy
  rw [sub_sub_cancel]
  let F := fun w : Space n => (1-r) • w + r • y
  have hF : Continuous F := by unfold F;fun_prop
  have h₁ : insert 0 V ⊆ F ⁻¹' V := by
    rintro w (h|h)
    · subst w
      simpa only [mem_preimage,F,smul_zero,zero_add] using hs y hy.2
    exact hv.convex h hy.1 (sub_nonneg.mpr hr') hr (by ring)
  have h₂ : Convex ℝ (F ⁻¹' V) := by
    intro a ha b hb α β hα hβ he
    have hx' : α • F a+β • F b ∈ V := hv.convex ha hb hα hβ he
    change F (α • a+β • b) ∈ V
    rw [show F (α • a+β • b) = α • F a+β • F b by
      unfold F
      rw [smul_add,smul_comm (1-r) α,smul_comm (1-r) β,smul_add α,smul_add β,
        add_add_add_comm (α • (1-r) • a) (α • r • y),← add_smul,he,one_smul]]
    exact hx'
  exact closedConvexHull_min h₁ h₂ (hv.compact.isClosed.preimage hF) hx

/-- Correcting the vertex without a mixed-volume inequality. -/
theorem augment_bound (hu : PR.Solid U) (hv : PR.Solid V) (hr : 0≤r) (hr' : r<1)
    (hs : ∀ y ∈ U, r • y ∈ V) (hsmall : delta U V < volume.real V) :
    delta V (augment V) ≤ ((1-r)⁻¹)^n * delta U V := by
  have hne : (V ∩ U).Nonempty := by
    by_contra hn
    have h₁ := measureReal_inter_add_diff hu.compact.measurableSet (μ:=volume)
      hv.compact.measure_lt_top.ne
    rw [not_nonempty_iff_eq_empty.mp hn,measureReal_empty,zero_add] at h₁
    exact (not_le.mpr hsmall) (h₁.ge.trans (le_add_of_nonneg_left measureReal_nonneg))
  have hl := transfer hne (hv.convex.inter hu.convex) (hv.compact.inter hu.compact)
    hv.compact (sub_pos.mpr hr') (sub_le_self 1 hr) (augment_mix hv hr hr'.le hs)
  have he : V \ (V ∩ U) = V \ U := by ext; simp
  rw [he] at hl
  have hd : delta V (augment V) = volume.real (augment V \ V) := by
    rw [delta,diff_eq_empty.mpr (subset_augment V),measureReal_empty,zero_add]
  rw [hd]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left measureReal_nonneg) (pow_nonneg (inv_pos.mpr (sub_pos.mpr hr')).le n))

end Planar.HG
