import BDNHull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

theorem gauge_order (ha : PR.Solid A) (hi : 0∈interior A)
    (hb : PR.Solid B) (hp : OP.Touch B x b) (h : reach A x • x ∈ B) :
    gauge B x ≤ gauge A x := by
  have hh := (sup_mem hb h b).trans_eq hp.support
  rwa [map_smul,smul_eq_mul,hp.eq,reach,inv_mul_le_iff₀ (gauge_good ha hi hp.nz),mul_one] at hh

/-- If the adjoined point is strictly below the new support plane,
the radial endpoint and the unique normal were unchanged. -/
theorem old (ha : PR.Solid A) (hi : 0∈interior A)
    (hu : OP.Unique A x a) (hb : OP.Touch (IAC.adjoin A p) x b) (hp : b p<1) :
    b=a := by
  have hB := IAC.solid ha p
  have h₀ := interior_mono (IAC.left A p) hi
  have he : b (reach (IAC.adjoin A p) x • x)=1 := by
    rw [map_smul,smul_eq_mul,hb.eq,reach,inv_mul_cancel₀ (gauge_good hB h₀ hb.nz).ne']
  have hm := exposed ha hp hb.support (ray hB h₀ hb.nz).2 he
  have hg := gauge_order ha hi hB hb (IAC.left _ _ (ray ha hi hb.nz).2)
  apply hu.2
  refine ⟨hb.nz,?_,hb.eq.trans (le_antisymm hg (gauge_order hB h₀ ha hu.1 hm))⟩
  obtain ⟨y,hy,hy',_⟩ := sup_bound ha b
  exact le_antisymm (hy'.trans_le ((sup_mem hB (IAC.left _ _ hy) b).trans_eq hb.support))
    (he.symm.trans_le (sup_mem ha hm b))

/-- Conversely a feasible old support remains the unique new one. -/
theorem kept (ha : PR.Solid A) (hi : 0∈interior A)
    (hu : OP.Touch A x a) (hb : OP.Unique (IAC.adjoin A p) x b) (hp : a p≤1) :
    a=b := by
  have hB := IAC.solid ha p
  have h₀ := interior_mono (IAC.left A p) hi
  have hs : supVal (IAC.adjoin A p) a=1 := by
    rw [IAC.sup_upper ha,hu.support,max_eq_left hp]
  have hh := ray_le hB h₀ hu.nz a
  rw [hs,hu.eq,reach,inv_mul_le_iff₀ (gauge_good hB h₀ hu.nz),mul_one] at hh
  exact hb.2 _ ⟨hu.nz,hs,hu.eq.trans (le_antisymm hh
    (gauge_order ha hi hB hb.1 (IAC.left _ _ (ray ha hi hu.nz).2)))⟩

/-- Exact threshold for the contact on a ray regular for both bodies.
Equality at the threshold is counted as genuine contact. -/
theorem detect (ha : PR.Solid A) (hi : 0∈interior A)
    (hu : OP.Unique A x a) (hb : OP.Unique (IAC.adjoin A p) x b) :
    b p=1 ↔ 1≤a p := by
  constructor
  · intro h
    by_contra! h'
    rw [kept ha hi hu.1 hb h'.le,h] at h'
    exact lt_irrefl _ h'
  intro h
  apply ((sup_mem (IAC.solid ha p) (IAC.right A p) b).trans_eq hb.1.support).eq_or_lt.resolve_right
  intro h'
  rw [old ha hi hu hb.1 h'] at h'
  exact not_lt_of_ge h h'

theorem mask (ha : PR.Solid A) (hi : 0∈interior A) (p : Space n) :
    ∀ᵐ ω ∂σ n, (nu (IAC.adjoin A p) 0 ω p=1 ↔ 1≤nu A 0 ω p) := by
  filter_upwards [unique_nu ha hi,unique_nu (IAC.solid ha p) (interior_mono (IAC.left A p) hi)]
    with ω h₁ h₂
  exact detect ha hi (h₁ 1 one_pos) (h₂ 1 one_pos)

end Planar.BDN
