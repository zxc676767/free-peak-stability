import KGShift

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LI

abbrev Z (n : ℕ) := Dimension.Space n
abbrev E (n : ℕ) := Z n × ℝ

variable {n : ℕ} {A B : Set (E n)} {x y : Z n} {a b t u v z : ℝ}

def base (A : Set (E n)) := Prod.fst '' A

def middle (A B : Set (E n)) := (1/2:ℝ) • A + (1-1/2:ℝ) • B

def fiber (A : Set (E n)) (x : Z n) := Prod.mk x ⁻¹' A

/-- The upper endpoint and the negative lower endpoint. Both functions
extend by zero off the projection. -/
def hi (A : Set (E n)) (x : Z n) := sSup (fiber A x)
def lo (A : Set (E n)) (x : Z n) := -sInf (fiber A x)

theorem base_compact (ha : IsCompact A) : IsCompact (base A) := ha.image continuous_fst

theorem base_convex (ca : Convex ℝ A) : Convex ℝ (base A) :=
  ca.linear_image (LinearMap.fst ℝ (Z n) ℝ)

theorem fiber_compact (ha : IsCompact A) (x : Z n) : IsCompact (fiber A x) := by
  have hs : IsCompact (A ∩ {p | p.1=x}) :=
    ha.inter_right (isClosed_eq continuous_fst continuous_const)
  have he : fiber A x = Prod.snd '' (A ∩ {p | p.1=x}) := by
    ext y
    constructor
    · intro h
      exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    rintro ⟨⟨a,b⟩,⟨hp,hx⟩,hy⟩
    change a=x at hx
    change b=y at hy
    subst a b
    exact hp
  rw [he]
  exact hs.image continuous_snd

theorem fiber_convex (ca : Convex ℝ A) (x : Z n) : Convex ℝ (fiber A x) := by
  intro u hu v hv a b ha hb hab
  have he := ca (show (x,u) ∈ A from hu) (show (x,v) ∈ A from hv) ha hb hab
  change (a • x+b • x,a • u+b • v) ∈ A at he
  rwa [← add_smul,hab,one_smul] at he

theorem fiber_nonempty (hx : x∈base A) : (fiber A x).Nonempty := by
  obtain ⟨⟨y,t⟩,h,rfl⟩ := hx
  exact ⟨t,h⟩

theorem outside (hx : x∉base A) : hi A x=0 ∧ lo A x=0 := by
  have he : fiber A x = ∅ :=
    eq_empty_of_forall_not_mem fun t ht => hx ⟨(x,t),ht,rfl⟩
  simp [hi,lo,he]

theorem top (ha : IsCompact A) (hx : x∈base A) : (x,hi A x) ∈ A :=
  (fiber_compact ha x).sSup_mem (fiber_nonempty hx)

theorem bottom (ha : IsCompact A) (hx : x∈base A) : (x,-lo A x) ∈ A := by
  rw [lo,neg_neg]
  exact (fiber_compact ha x).sInf_mem (fiber_nonempty hx)

theorem bounds (ha : IsCompact A) (ht : (x,t)∈A) : t ∈ Icc (-lo A x) (hi A x) := by
  rw [lo,neg_neg]
  exact ⟨csInf_le (fiber_compact ha x).bddBelow ht,le_csSup (fiber_compact ha x).bddAbove ht⟩

theorem edge (ha : IsCompact A) (hx : x∈base A) : -lo A x ≤ hi A x :=
  (bounds ha (top ha hx)).1

theorem slice (ha : IsCompact A) (ca : Convex ℝ A) (hx : x∈base A) (t : ℝ) :
    (x,t)∈A ↔ t∈Icc (-lo A x) (hi A x) :=
  ⟨bounds ha,fun ht => (fiber_convex ca x).ordConnected.out (bottom ha hx) (top ha hx) ht⟩

end Planar.LI
