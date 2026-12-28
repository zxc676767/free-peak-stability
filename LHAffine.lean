import LHBound

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

theorem endpoint (h : LA.Star u v a b x y)
    (hw : LA.w s c y < LA.w s c x)
    (hl : LA.w s c u=l*LA.w s c x+(1-l)*LA.w s c y)
    (ht : LA.w s c v=t*LA.w s c x+(1-t)*LA.w s c y) :
    (u=x ∧ l=1) ∨ (v=y ∧ t=0) := by
  rcases h with ⟨_,_,rfl⟩|⟨rfl,_,_⟩
  · right
    exact ⟨rfl,(mul_eq_zero.mp (show t*(LA.w s c x-LA.w s c y)=0 by
      linarith only [ht])).resolve_right (sub_pos.mpr hw).ne'⟩
  left
  refine ⟨rfl,sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (show (l-1)*(LA.w s c x-LA.w s c y)=0 by
      linarith only [hl])).resolve_right (sub_pos.mpr hw).ne'

def error (U B X Y P : Set (Space 2)) (t : ℝ) :=
  mixed U P-mixed B P-t*(mixed X P-mixed Y P)

theorem error_transfer (hU : PR.Solid U) (hB : PR.Solid B) (hX : PR.Solid X)
    (hY : PR.Solid Y) (hP : Body P) (h : Summand K P R) (hR : 0≤R)
    (h₁ : Above U X Y r) (h₂ : Above B X Y t)
    (he : (U=X ∧ r=1) ∨ (B=Y ∧ t=0)) :
    |error U B X Y P (r-t)| ≤ R*|error U B X Y K (r-t)| := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₃ := h₂.transfer hB hU hY h
    have h₄ := h₂ P hP
    have h₅ := mul_le_mul_of_nonneg_left (neg_le_abs (error U B U Y K (1-t))) hR
    unfold residual at h₃ h₄
    unfold error at *
    rw [abs_of_nonpos (by linarith only [h₄] :
      mixed U P-mixed B P-(1-t)*(mixed U P-mixed Y P)≤0)]
    linarith only [h₃,h₅]
  have h₃ := h₁.transfer hU hX hB h
  have h₄ := h₁ P hP
  have h₅ := mul_le_mul_of_nonneg_left (le_abs_self (error U B X B K (r-0))) hR
  unfold residual at h₃ h₄
  unfold error at *
  rw [abs_of_nonneg (by linarith only [h₄] :
    0≤mixed U P-mixed B P-(r-0)*(mixed X P-mixed B P))]
  linarith only [h₃,h₅]

theorem scalar_error (hB : PR.Solid B) (hb : volume.real B=1)
    (he : 0≤e) (hu : mixed U B ∈ Icc 1 (1+e))
    (hx : 1-e≤mixed X B) (hy : 1-e≤mixed Y B)
    (hr : r∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (h₁ : Above U X Y r) (h₂ : Above B X Y t) :
    |(r-t)*(mixed X B-mixed Y B)|≤3*e := by
  have hc := (diag hB).trans hb
  have h₃ := Above.cap hr hu.2 hx hy
  have h₄ := Above.cap ht (hc.le.trans (le_add_of_nonneg_right he)) hx hy
  have hh := h₁ B (body hB)
  have hh' := h₂ B (body hB)
  unfold residual at hh hh' h₃ h₄
  rw [abs_le]
  constructor <;> linarith only [hh,hh',h₃,h₄,hu.1,hu.2,hc,he]

end Planar.LH
