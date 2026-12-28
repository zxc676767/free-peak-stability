import ODResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

/-- Continuous homogeneous normal data with concave dependence on position.
The sequential condition is imposed on both variables jointly. -/
structure Sweep (b : ℕ → Dual 2 → Space 2 → ℝ) (U : Dual 2 → Space 2 → ℝ) : Prop where
  cont : ∀ j, Continuous (Function.uncurry (b j))
  hom : ∀ j p, ∀ r : ℝ, 0<r → ∀ x, b j (r • p) x=r*b j p x
  conc : ∀ j p, ConcaveOn ℝ univ (b j p)
  moves : ∀ l : ℕ → ℕ, StrictMono l →
    ∀ {p : ℕ → Dual 2} {x : ℕ → Space 2} {q : Dual 2} {y : Space 2},
    Tendsto p atTop (𝓝 q) → Tendsto x atTop (𝓝 y) →
    Tendsto (fun j => b (l j) (p j) (x j)) atTop (𝓝 (U q y))

def slice (K : Profile₂) (t : ℝ) (U : Dual 2 → Space 2 → ℝ) :=
  {x | ∀ p : Dual 2, p x ≤ supVal K.body p+t*U p x}

theorem slice_convex (ht : 0≤t) (hc : ∀ p, ConcaveOn ℝ univ (U p)) :
    Convex ℝ (slice K t U) := by
  intro x hx y hy c d hc' hd' he p
  have h := (hc p).2 (mem_univ x) (mem_univ y) hc' hd' he
  rw [smul_eq_mul,smul_eq_mul] at h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h ht,
    mul_le_mul_of_nonneg_left (hx p) hc',mul_le_mul_of_nonneg_left (hy p) hd',
    congrArg (fun e => e*supVal K.body p) he]

theorem mem_polar_iff
    (hh : ∀ p, ∀ r : ℝ, 0<r → ∀ x, U (r • p) x=r*U p x) {x : Space 2} :
    x∈slice K t U ↔ ∀ p∈bodyPolar K.body, p x ≤ 1+t*U p x := by
  constructor
  · intro hx p hp
    obtain ⟨y,hy,hv,_⟩ := sup_bound (solid K) p
    exact (hx p).trans (by rw [hv];gcongr;exact hp _ hy)
  intro hx p
  by_cases hz : p=0
  · subst p
    have ha := hh 0 2 (by norm_num) x
    obtain ⟨y,_,hy,_⟩ := sup_bound (solid K) 0
    rw [smul_zero] at ha
    simp [hy,show U 0 x=0 by linarith only [ha]]
  obtain ⟨r,hr,hp,hq⟩ := normalized K hz
  have hi := hx _ hp
  change r*p x ≤ 1+t*U (r • p) x at hi
  rw [hh _ _ hr,← hq,OC.sup_smul (solid K) p hr] at hi
  exact le_of_mul_le_mul_left (by linarith only [hi]) hr

/-- The local bound on the perturbation is enough even without a global
Lipschitz constant. A segment from the origin would otherwise meet the
auxiliary sphere, contradicting inactivity of that constraint. -/
theorem cut (ht : 0<t) (hA : 0≤A) (hs : t*A<1/2) (hr : 0<R)
    (hk : K.body ⊆ closedBall 0 (R/3))
    (hc : Continuous (Function.uncurry U))
    (hh : ∀ p, ∀ r : ℝ, 0<r → ∀ x, U (r • p) x=r*U p x)
    (hf : ∀ p, ConcaveOn ℝ univ (U p))
    (hb : ∀ p∈bodyPolar K.body, ∀ x∈closedBall 0 R, |U p x|≤A) :
    ∃ H : Profile₂, H.body=slice K t U ∧ Perturb K H A t U ∧
      H.body ⊆ closedBall 0 R := by
  obtain ⟨H,he,h⟩ := LZ.realize K R A t U hr ht hA hs hk
    (fun p _ => (hf p).subset (subset_univ _) (convex_closedBall _ _)) hc hb
  have sub : H.body ⊆ closedBall 0 R := by
    rw [he]
    exact fun _ hy => mem_closedBall_zero_iff.mpr hy.1
  refine ⟨H,?_,h,sub⟩
  rw [he]
  have hz : (0:Space 2)∈slice K t U := by
    have h₀ := interior_subset H.hi
    rw [he] at h₀
    exact (mem_polar_iff hh).mpr h₀.2
  ext x
  constructor
  · exact fun hx => (mem_polar_iff hh).mpr hx.2
  intro hx
  refine ⟨?_,(mem_polar_iff hh).mp hx⟩
  by_contra! hex
  let a := R/‖x‖
  have h₁ : 0<a := div_pos hr (hr.trans hex)
  have h₂ : a≤1 := (div_le_one (hr.trans hex)).mpr hex.le
  have hi : a • x ∈ slice K t U := by
    simpa using (slice_convex ht.le hf) hx hz h₁.le (sub_nonneg.mpr h₂) (add_sub_cancel _ _)
  have hu : ‖a • x‖=R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h₁]
    exact div_mul_cancel₀ _ (hr.trans hex).ne'
  exact (not_lt_of_ge hu.ge) (LZ.inactive K.hc K.hi hr ht hs hk hb
    (show a • x ∈ wulff K.body R t U from ⟨hu.le,(mem_polar_iff hh).mp hi⟩))

end Planar.PE
