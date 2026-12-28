import LNBase

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LN
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ} {x y : Space n}

variable {L : ℝ}

def Bdd (A : Set (Space n)) (f : Space n → ℝ) :=
  ∃ M : ℝ, ∀ x ∈ A, |f x| ≤ M

def Radius (A : Set (Space n)) (L : ℝ) := ∀ x ∈ A, ‖x‖ ≤ L

def Regular (L : ℝ) (f : Space n → ℝ) :=
  ∀ x y, |f x - f y| ≤ L * dist x y

def Valid (A B : Set (Space n)) (f g : Space n → ℝ) :=
  ∀ x ∈ A, ∀ y ∈ B, ⟪x,y⟫ ≤ f x + g y

def conjugate (B : Set (Space n)) (g : Space n → ℝ) (x : Space n) :=
  sSup ((fun y => ⟪x,y⟫-g y) '' B)

theorem Regular.cont (hL : 0<L) (hf : Regular L f) : Continuous f := by
  have h : LipschitzWith ⟨L,hL.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hf x y
  exact h.continuous

theorem Bdd.of_cont (ha : IsCompact A) (hf : Continuous f) : Bdd A f := by
  obtain ⟨M,hM⟩ := ha.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M,fun x hx => by simpa using hM x hx⟩

theorem conj_ge (hB : Radius B L) (hg : Bdd B g) (hy : y ∈ B)
    (x : Space n) : ⟪x,y⟫ - g y ≤ conjugate B g x := by
  obtain ⟨M,hM⟩ := hg
  apply le_csSup _ (show _ ∈ (fun z => ⟪x,z⟫-g z) '' B from ⟨y,hy,rfl⟩)
  refine ⟨‖x‖*L+M,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have h := (le_abs_self _).trans ((abs_real_inner_le_norm x z).trans
    (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _)))
  change ⟪x,z⟫-g z ≤ _
  linarith only [h,(abs_le.mp (hM _ hz)).1]

theorem conj_le (hb : B.Nonempty) {c : ℝ} (h : ∀ y ∈ B, ⟪x,y⟫-g y ≤ c) :
    conjugate B g x ≤ c := by
  apply csSup_le (hb.image _)
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

theorem conj_regular (hb : B.Nonempty) (hB : Radius B L) (hg : Bdd B g) :
    Regular L (conjugate B g) := by
  have aux (x z : Space n) :
      conjugate B g x ≤ L*dist x z + conjugate B g z := by
    refine conj_le hb fun y hy => ?_
    have h := (le_abs_self _).trans ((abs_real_inner_le_norm (x-z) y).trans
      (mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)))
    rw [inner_sub_left] at h
    rw [dist_eq_norm,mul_comm L]
    linarith only [h,conj_ge hB hg hy z]
  intro x y
  have h := aux y x
  rw [dist_comm] at h
  rw [abs_le]
  constructor <;> linarith only [h,aux x y]

theorem conj_convex (ha : Convex ℝ A) (hb : B.Nonempty) (hB : Radius B L)
    (hg : Bdd B g) : ConvexOn ℝ A (conjugate B g) := by
  refine ⟨ha,?_⟩
  intro x _ z _ r t hr ht he
  simp only [smul_eq_mul]
  refine conj_le hb fun y hy => ?_
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (conj_ge hB hg hy x) hr,
    mul_le_mul_of_nonneg_left (conj_ge hB hg hy z) ht,
    congrArg (fun u => u*g y) he]

theorem conj_reverse (hA : Radius A L) (hf : Bdd A f) :
    Valid A B f (conjugate A f) := by
  intro x hx y _
  rw [real_inner_comm]
  linarith only [conj_ge hA hf hx y]

theorem conj_shift (hf : Regular L f) (ha : A.Nonempty)
    (hA : Radius A L) (hL : 0<L) (h : Bdd A f) :
    |conjugate A f 0 + f 0| ≤ L*L := by
  have hu (x : Space n) (hx : x ∈ A) : |f x-f 0| ≤ L*L := by
    refine (hf x 0).trans ?_
    rw [dist_zero_right]
    exact mul_le_mul_of_nonneg_left (hA x hx) hL.le
  rw [abs_le]
  constructor
  · obtain ⟨x,hx⟩ := ha
    have h' := conj_ge hA h hx 0
    rw [inner_zero_left] at h'
    linarith only [h',(abs_le.mp (hu x hx)).2]
  rw [← le_sub_iff_add_le]
  refine conj_le ha fun x hx => ?_
  rw [inner_zero_left]
  linarith only [(abs_le.mp (hu x hx)).1]

end Planar.LN

