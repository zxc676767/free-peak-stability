import KLBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

def line (x y p : ℝ) (z : ℝ) := y+p*(z-x)
def quad (x y p t : ℝ) := y*(t-x) + p*(t-x)^2/2

theorem line_int (x y p : ℝ) : Continuous (line x y p) := by unfold line;fun_prop

theorem line_area (x y p t : ℝ) :
    (∫ z in x..t, line x y p z) = quad x y p t := by
  unfold line quad
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun z : ℝ => p*(z-x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem ordered (h : Exposed A Y X) (hp : q<p) : (X p).1≤(X q).1 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [(h p).2 _ (h q).1,(h q).2 _ (h p).1]

variable (P : Face A Y)

theorem lower_line (h : Exposed A Y X) (hp : q<p)
    (hz : z∈Icc (X p).1 (X q).1) :
    line (X p).1 (Y (X p)) q z ≤ P.F z := by
  obtain ⟨ha,ha',_⟩ := P.peak h p
  obtain ⟨hb,hb',_⟩ := P.peak h q
  have hl := (h q).2 _ (h p).1
  have hu := ordered h hp
  rcases hu.eq_or_lt with he|hlt
  · have he' : z=(X p).1 := le_antisymm (hz.2.trans_eq he.symm) hz.1
    simp only [he',line,sub_self,mul_zero,add_zero,ha',le_refl]
  let a := ((X q).1-z)/((X q).1-(X p).1)
  let b := (z-(X p).1)/((X q).1-(X p).1)
  have hd := sub_pos.mpr hlt
  have ha₀ : 0≤a := div_nonneg (sub_nonneg.mpr hz.2) hd.le
  have hb₀ : 0≤b := div_nonneg (sub_nonneg.mpr hz.1) hd.le
  have he : a+b=1 := by unfold a b;field_simp
  have he' : a*(X p).1+b*(X q).1=z := by unfold a b;field_simp;ring
  have hc := P.concave.2 ha hb ha₀ hb₀ he
  simp only [smul_eq_mul,he',ha',hb'] at hc
  unfold line
  linarith only [hc,mul_le_mul_of_nonneg_left hl hb₀,
    congrArg (fun v => q*v) he',congrArg (fun v => (Y (X p)-q*(X p).1)*v) he]

theorem local_area (h : Exposed A Y X) (hp : q<p) :
    let a := (X p).1
    let b := (X q).1
    let d := quad a (Y (X p)) p b - ∫ z in a..b, P.F z
    0 ≤ d ∧ d ≤ (p-q)*(P.r-P.l)*(b-a) := by
  intro a b d
  have ho : a≤b := ordered h hp
  have ha := (P.peak h p).1
  have hb := (P.peak h q).1
  have h₁ := intervalIntegral.integral_mono_on ho (P.int ha hb)
    ((line_int a (Y (X p)) p).intervalIntegrable _ _) (fun z hz =>
      (P.peak h p).2.2 z ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩)
  have h₂ := intervalIntegral.integral_mono_on ho
    ((line_int a (Y (X p)) q).intervalIntegrable _ _) (P.int ha hb)
    (fun z hz => lower_line P h hp hz)
  rw [line_area] at h₁ h₂
  refine ⟨sub_nonneg.mpr h₁,?_⟩
  have hle : b-a≤2*(P.r-P.l) := by
    change P.l≤a ∧ a≤P.r at ha
    change P.l≤b ∧ b≤P.r at hb
    linarith only [ha.1,hb.2,P.lr]
  unfold d quad
  unfold quad at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hle
    (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr ho))]

end Planar.KL
