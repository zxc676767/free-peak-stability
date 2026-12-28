import BAGUpper
import IMStrict
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAR
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}
open BAG IGH
variable {A B : ℕ → Set (Space (m+2))} {d : ℕ → ℝ} {r C : ℝ}

def loss (s : ℝ) (P Q : ℕ → Space (m+2) → ℝ) (j : ℕ) :=
  (BL.tv (P j) (Q j)-FP.dist s (P j))/BAH.rate s P j

def Best (s : ℝ) (P : ℕ → Space (m+2) → ℝ) (C : ℝ) :=
  Tendsto (fun j => FP.dist s (P j)/BAH.rate s P j) atTop (𝓝 C)

theorem loss_limit
    (h : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop (𝓝 C))
    (hr : Best s P r) :
    Tendsto (loss s P Q) atTop (𝓝 (C-r)) :=
  (h.sub hr).congr' (Eventually.of_forall fun _ => (sub_div _ _ _).symm)

theorem loss_nonneg (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s) :
    ∀ᶠ j in atTop, 0≤loss s P Q j :=
  hQ.mono fun _ hj => div_nonneg (sub_nonneg.mpr (FP.upper hj.1 hj.2)) (Real.sqrt_nonneg _)

theorem loss_zero (h : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop (𝓝 C)) :
    Tendsto (loss s P Q) atTop (𝓝 0) ↔ Best s P C := by
  constructor
  · intro he
    have ht := h.sub he
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall fun j => by
      dsimp only [loss]; rw [←sub_div,sub_sub_cancel])
  intro he
  simpa only [sub_self] using loss_limit h he

theorem split (h : Aligned K A B J d F) (he : 0<OR.relaxed K F)
    (a : ℝ) (s : ℝ) (p : Space (m+2)) :
    model s K F p-a*IGM.peak s K F p/2 =
      model s K F p*(1-a*Real.sqrt (OR.relaxed K F)) := by
  rw [IGH.model,h.unit]
  have := (Real.sqrt_pos.mpr he).ne'
  field_simp
  ring

theorem saturated (ha : 0<a) (he : 0<r) :
    1-a*Real.sqrt r=0 ↔ a^2*r=1 := by
  have hx := Real.sq_sqrt he.le
  have ht : (a*Real.sqrt r)^2=a^2*r := by rw [mul_pow,hx]
  constructor
  · intro h
    rw [←ht,show a*Real.sqrt r=1 by linarith only [h],one_pow]
  intro h
  nlinarith only [ht,h,mul_pos ha (Real.sqrt_pos.mpr he)]

theorem slack (he : 0<r) (hb : a^2*r≤1) : 0≤1-a*Real.sqrt r := by
  have ht : (a*Real.sqrt r)^2≤1 := by rw [mul_pow,Real.sq_sqrt he.le];exact hb
  nlinarith only [ht,sq_nonneg (a*Real.sqrt r-1)]

end Planar.BAR
