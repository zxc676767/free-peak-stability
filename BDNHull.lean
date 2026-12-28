import IACHull
import ICWContact
import BCWFan
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

theorem member (ha : PR.Solid A) :
    x∈IAC.adjoin A p ↔ ∃ y∈A, ∃ t∈Icc (0:ℝ) 1, (1-t) • y+t • p=x := by
  constructor
  · intro hx
    have hc := OP.center_body ha p
    have h₁ : A ∪ {p} ⊆ NJ.center (BCW.fan (NJ.center A p)) (-p) := by
      rintro z (hz|rfl)
      · exact BCW.base _ (show -p+z∈NJ.center A p by simpa [NJ.center] using hz)
      change -z+z∈BCW.fan (NJ.center A z)
      rw [neg_add_cancel]
      exact BCW.tip _
    have h₂ : -p+x ∈ BCW.fan (NJ.center A p) :=
      closedConvexHull_min h₁ ((BCW.fan_convex _).translate_preimage_right _)
        ((BCW.fan_compact hc.compact hc.convex hc.nonempty).isClosed.preimage
          (continuous_const.add continuous_id)) hx
    obtain ⟨y,hy,t,ht,he⟩ := BCW.rays hc.convex hc.nonempty h₂
    refine ⟨p+y,hy,1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
    rw [sub_sub_cancel,smul_add,he,sub_smul,one_smul]
    abel
  rintro ⟨y,hy,t,ht,rfl⟩
  exact (IAC.solid ha p).convex (IAC.left _ _ hy) (IAC.right _ _) (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel ..)

/-- The closed hull used by IAC agrees with the ordinary convex hull. -/
theorem hull (ha : PR.Solid A) (p : Space n) :
    IAC.adjoin A p = convexHull ℝ (A ∪ {p}) := by
  refine Subset.antisymm ?_ (convexHull_min subset_closedConvexHull (IAC.solid ha p).convex)
  intro x hx
  obtain ⟨y,hy,t,ht,rfl⟩ := (member ha).mp hx
  exact (convex_convexHull ℝ (A ∪ {p})) (subset_convexHull _ _ (Or.inl hy))
    (subset_convexHull _ _ (Or.inr rfl)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

/-- Every support face missing the new point was already in the old body. -/
theorem exposed (ha : PR.Solid A) (hp : b p<1) (hs : supVal (IAC.adjoin A p) b=1)
    (hx : x∈IAC.adjoin A p) (he : b x=1) : x∈A := by
  obtain ⟨y,hy,t,ht,rfl⟩ := (member ha).mp hx
  rcases ht.1.eq_or_lt with rfl|ht'
  · simpa using hy
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have h := (sup_mem (IAC.solid ha p) (IAC.left A p hy) b).trans_eq hs
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2),
    mul_lt_mul_of_pos_left hp ht']

end Planar.BDN
