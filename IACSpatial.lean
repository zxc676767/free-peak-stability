import IACNear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}
variable {R : ℝ} {g : Space n → ℝ}

/-- Correction with a moving vertex. The artificial outer cutoff can be removed
once the smallness bound below holds. -/
def spatial (C : Set (Space n)) (z : Space n) (δ : ℝ) (D : Dual n → ℝ)
    (g : Space n → ℝ) :=
  {y | ∀ p∈bodyPolar C, p y≤1+δ*(D p*g (y-z))}

theorem spatial_sandwich (hs : PR.Solid C) (hz : 0∈interior C)
    (hd : 0<δ) (ha : 0<A) (hsmall : δ*A<1/2)
    (hR : 0<R) (hu : C ⊆ closedBall 0 (R/3))
    (hn : ∀ p, D p≤0) (hg : ∀ y, 0≤g y)
    (hb : ∀ p∈bodyPolar C, ∀ y∈closedBall 0 R, |D p*g (y-x)|≤A) :
    (1-δ*A) • C ⊆ spatial C x δ D g ∧ spatial C x δ D g ⊆ (1+2*(δ*A)) • C := by
  constructor
  · rintro _ ⟨y,hy,rfl⟩ p hp
    have ht : 0≤1-δ*A := by linarith only [hsmall]
    have h' : (1-δ*A) • y∈closedBall (0:Space n) R := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      have hu' := mem_closedBall_zero_iff.mp (hu hy)
      linarith only [hu',hR,mul_nonneg (mul_pos hd ha).le (norm_nonneg y)]
    rw [map_smul,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hp _ hy) ht
    linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp (hb p hp _ h')).1 hd.le]
  intro y hy
  have ha' := mul_pos hd ha
  have hv : 0<1+2*(δ*A) := by positivity
  refine ⟨(1+2*(δ*A))⁻¹ • y,interior_subset ?_,smul_inv_smul₀ hv.ne' _⟩
  by_contra h
  obtain ⟨p,hp,he,_⟩ := touch hs.convex hz h
  rw [map_smul,smul_eq_mul,inv_mul_eq_div,div_eq_iff hv.ne'] at he
  linarith only [he,hy p hp,ha',mul_nonpos_of_nonneg_of_nonpos hd.le
    (mul_nonpos_of_nonpos_of_nonneg (hn p) (hg (y-x)))]

theorem spatial_mem (hx : x∈C) (h₀ : g 0=0) (D : Dual n → ℝ) (δ : ℝ) :
    x∈spatial C x δ D g := by
  intro p hp
  rw [sub_self,h₀,mul_zero,mul_zero,add_zero]
  exact hp _ hx

theorem concave_shift (h : ConvexOn ℝ univ g) (x : Space n)
    {b : ℝ} (hb : b≤0) (R : ℝ) :
    ConcaveOn ℝ (closedBall 0 R) (fun y => b*g (y-x)) := by
  refine ⟨convex_closedBall _ _,fun y _ z _ a c ha hc hac => ?_⟩
  have he : a • y + c • z-x = a • (y-x)+c • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hac,one_smul]
  dsimp only
  rw [he,smul_eq_mul,smul_eq_mul]
  have hl := h.2 (mem_univ (y-x)) (mem_univ (z-x)) ha hc hac
  rw [smul_eq_mul,smul_eq_mul] at hl
  linarith only [mul_le_mul_of_nonpos_left hl hb]

theorem spatial_realize [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hd : 0<δ) (ha : 0<A) (hsmall : δ*A<1/2)
    (hR : 0<R) (hu : C ⊆ closedBall 0 (R/3))
    (hc : Continuous D) (hn : ∀ p, D p≤0)
    (hgc : Continuous g) (hg : ∀ y, 0≤g y) (hg' : ConvexOn ℝ univ g)
    (hb : ∀ p∈bodyPolar C, ∀ y∈closedBall 0 R, |D p*g (y-x)|≤A) :
    ∃ (ht : PR.Solid (spatial C x δ D g)) (hw : 0∈interior (spatial C x δ D g)),
      LY.Perturb (chart hs hz) (chart ht hw) A δ (fun p y => D p*g (y-x)) := by
  obtain ⟨J,he,h⟩ := LZ.realize (chart hs hz) R A δ (fun p y => D p*g (y-x)) hR hd ha.le hsmall hu
    (fun p _ => concave_shift hg' x (hn p) _)
    ((hc.comp continuous_fst).mul (hgc.comp (continuous_snd.sub continuous_const))) hb
  have he' : J.body=spatial C x δ D g := by
    rw [he]
    refine Set.Subset.antisymm (fun _ hy => hy.2) ?_
    intro y hy
    refine ⟨?_,hy⟩
    obtain ⟨w,hw,rfl⟩ := (spatial_sandwich hs hz hd ha hsmall hR hu hn hg hb).2 hy
    have hl := mem_closedBall_zero_iff.mp (hu hw)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+2*(δ*A))]
    linarith only [hl,hR,mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg w)]
  have hs' : PR.Solid J.body := by
    refine ⟨J.hk,J.hc,ENNReal.toReal_pos ?_ J.hk.measure_lt_top.ne⟩
    exact ne_of_gt ((isOpen_interior.measure_pos volume ⟨0,J.hi⟩).trans_le
      (measure_mono interior_subset))
  rw [←he']
  exact ⟨hs',J.hi,h.cap,h.active,h.bound⟩

end Planar.IAC
