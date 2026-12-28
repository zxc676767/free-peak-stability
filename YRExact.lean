import YRStep

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {u d₀ : ℝ} {f : Space (m+2) → ℝ}

private theorem algebra {a b : ℝ} (ha : 0<a) (hb : 0<b) (c β : ℝ) (h : 0<b+c*β) :
    a*(c*(a⁻¹-b⁻¹)*(b/(b+c*β))) = c+(a+c*β)*(-c/(b+c*β)) ∧
    a*(1+c*(a⁻¹-b⁻¹)*(b/(b+c*β))*β)=(a+c*β)*(b/(b+c*β)) := by
  constructor <;> field_simp <;> ring

theorem match_shell (f : Space (m+2) → ℝ) (x : Space (m+2))
    (hu : 0<u) (hy : 0<y) (ht : 0<t) (hp : 0<denom s u d₀ β t) :
    shell (shell (sectionAt s u t f) (jump s u d₀ β y t • x)
      (1+jump s u d₀ β y t*β)) 0 (ZU.rad s u y) =
    shell (trial s u d₀ f β x t) ((u*d₀) • x) (denom s u d₀ β y) := by
  have ha : ZU.rad s u y * jump s u d₀ β y t =
      (u*d₀)+denom s u d₀ β y * (-(u*d₀)/denom s u d₀ β t) :=
    (algebra (ZU.rad_pos s hu hy) (ZU.rad_pos s hu ht) (u*d₀) β hp).1
  have hb : ZU.rad s u y*(1+jump s u d₀ β y t*β)=denom s u d₀ β y*ratio s u d₀ β t :=
    (algebra (ZU.rad_pos s hu hy) (ZU.rad_pos s hu ht) (u*d₀) β hp).2
  rw [XU.origin_shell,XU.scaled_shell,smul_smul,ha,hb,shell_identity s _ _ _ _ hu ht,
    BL.shell,BL.shell,BL.shell,image_image]
  simp only [movement,smul_add,smul_smul,add_smul,add_assoc]

theorem trial_exact (f : Space (m+2) → ℝ) (x : Space (m+2))
    (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (ht : 0<t) (hp : 0<denom s u d₀ β t) :
    delta (level f y) (shell (trial s u d₀ f β x t) ((u*d₀) • x) (denom s u d₀ β y))/(u*d₀) =
      ZU.rad s u y^(m+2)*|ZU.shift s u y t| * rate s u d₀ f β x y t := by
  rw [←ZU.scaled_section f s hu hy,←match_shell f x hu hy ht hp,
    delta_shell _ _ _ (ZU.rad_pos s hu hy),rate]
  by_cases he : y=t
  · subst y
    simp [jump,ZU.step_same,BL.shell,HG.delta]
  have hn := ZU.step_ne s hu hd hy ht he
  have hp' := mul_pos hu hd
  have hh : u*d₀*|ZU.shift s u y t|=|ZU.step s u d₀ y t| := by
    rw [ZU.step,abs_mul,abs_of_pos hp']
  rw [div_eq_iff hp'.ne']
  generalize HG.delta _ _=D
  rw [mul_right_comm _ (_ / _) (u*d₀),mul_assoc _ (|_|),mul_comm (|_|),hh,
    mul_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr hn)]

end Planar.YR
