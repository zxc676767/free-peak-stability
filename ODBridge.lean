import ODResize
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {X Y : Set (Space 2)} {r t : ℝ}
open JS LP

theorem scalar {a b d l t c x y z : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (h₁ : t*d=(1-l)*a) (h₂ : (1-t)*d=l*b) :
    x≤t*(z+c/a)+(1-t)*(z+y/b) ↔ d*(x-z)≤(1-l)*c+l*y := by
  have h₃ : d*t*(c/a)=(1-l)*c := by rw [mul_comm d,h₁]; field_simp;ring
  have h₄ : d*(1-t)*(y/b)=l*y := by rw [mul_comm d,h₂]; field_simp;ring
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hd.le,h₃,h₄]
  intro h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,h₃,h₄]

theorem bridge {a b d l t : ℝ} (hx : PR.Solid X) (hy : PR.Solid Y) (hxy : X⊆Y)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (h₁ : t*d=(1-l)*a) (h₂ : (1-t)*d=l*b)
    (e : planeMap) (o u z : Space 2) :
    actual (resized X e o a) (resized Y e o b) u z t =
      move (z+(2*t-1) • u) (resized (NA.bridge X Y l) e o d) := by
  ext x
  let y := x+z+(2*t-1) • u
  have he : x∈move (z+(2*t-1) • u) (resized (NA.bridge X Y l) e o d) ↔
      y∈resized (NA.bridge X Y l) e o d := by
    constructor
    · rintro ⟨w,hw,h⟩
      have hy' : y=w := by unfold y;rw [← h,add_assoc];exact sub_add_cancel _ _
      rwa [hy']
    exact fun h => ⟨y,h,by unfold y;rw [add_assoc];exact add_sub_cancel_right _ _⟩
  rw [he,resized_mem,NL.bridge_iff hx hy hxy]
  have hf (p : Dual 2) :
      p y ≤ t*supVal (resized X e o a) p+(1-t)*supVal (resized Y e o b) p ↔
      (p.comp e.toContinuousLinearMap) (d • e.symm (y-o)) ≤
      (1-l)*NL.ht X (p.comp e.toContinuousLinearMap)+l*NL.ht Y (p.comp e.toContinuousLinearMap) := by
    rw [resized_support hx ha,resized_support hy hb,scalar ha hb hd h₁ h₂,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_smul,
      e.apply_symm_apply,map_smul,smul_eq_mul,map_sub]
    rfl
  constructor
  · intro h p
    let q := p.comp e.symm.toContinuousLinearMap
    have hq : q.comp e.toContinuousLinearMap=p := by
      ext v
      simp [q]
    have hh := (hf q).mp (h q)
    rwa [hq] at hh
  exact fun h p => (hf p).mpr (h _)

end Planar.OD
