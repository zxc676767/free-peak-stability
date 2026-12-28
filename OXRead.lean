import OURealize
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OX
open Dimension NI ND NP NJ OQ ON Ref OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {s E u v τ η : ℝ} {g : Dir (m+2) → ℝ} {δ : ℕ → ℝ}
  {R : ℕ → Trial m} {F : Space (m+2) → ℝ}

def sectionAt (s τ y : ℝ) (F : Space (m+2) → ℝ) :=
  (Ref.T s y+2*τ)⁻¹ • level F y

def separation (s τ u v : ℝ) :=
  (Ref.T s v-Ref.T s u)/((Ref.T s u+2*τ)*(Ref.T s v+2*τ))

theorem two_levels (P : Trial m) (hτ : 0<τ)
    (hF : ∀ y≥0, level F y=Ref.T s y • OQ.mid P.A P.B+τ • ((2:ℝ) • P.B))
    (hu : 0<u) (hv : u<v) (p : Dual (m+2)) :
    (supVal (sectionAt s τ u F) p-supVal (sectionAt s τ v F) p)/τ =
      separation s τ u v*(supVal P.B p-supVal P.A p) := by
  have ht := OU.layer_difference P.G.H.left P.G.H.right
    (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num)
    (T_pos s hu).le (T_strict s hv) hτ
    (show OQ.mid P.A P.B=ON.segment P.A P.B (1/2) from rfl)
    (show (2:ℝ) • P.B=(1-(1/2:ℝ))⁻¹ • P.B by norm_num) p
  rw [show τ/(1-1/2)=2*τ by ring] at ht
  rw [sectionAt,sectionAt,hF _ hu.le,hF _ (hu.trans hv).le]
  exact ht

theorem two_error (P : Trial m) (hτ : 0<τ)
    (hF : ∀ y≥0, level F y=Ref.T s y • OQ.mid P.A P.B+τ • ((2:ℝ) • P.B))
    (hu : 0<u) (hv : u<v) (η : ℝ) (Z : Set (Space (m+2))) :
    error 2 Z (sectionAt s τ v F) (sectionAt s τ u F) 0 (τ*separation s τ u v*η) g =
      error 2 Z P.A P.B 0 η g := by
  have hs : 0<separation s τ u v :=
    div_pos (sub_pos.mpr (T_strict s hv)) (mul_pos
      (add_pos (T_pos s hu) (by positivity)) (add_pos (T_pos s (hu.trans hv)) (by positivity)))
  apply integral_congr_ae
  filter_upwards with ω
  rw [OQ.loss,OQ.loss,div_mul_eq_div_div,div_mul_eq_div_div,two_levels P hτ hF hu hv,
    mul_div_cancel_left₀ _ hs.ne']

variable {d l : ℕ → ℝ} {G : ℕ → Space (m+2) → ℝ}

theorem readout (hr : Recovery K 0 2 g E d R)
    (ha : ∀ᶠ j in atTop, 0<l j ∧ ∀ y≥0, level (G j) y=
      Ref.T s y • OQ.mid (R j).A (R j).B+l j • ((2:ℝ) • (R j).B))
    (a b t : ℕ → ℝ) (hu : ∀ j, 0<a j) (hv : ∀ j, a j<b j)
    (ht : ∀ j, t j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => error 2 (ON.segment (R j).A (R j).B (t j))
      (sectionAt s (l j) (b j) (G j)) (sectionAt s (l j) (a j) (G j)) 0
      (l j*separation s (l j) (a j) (b j)*d j) g) atTop (𝓝 0) := by
  exact (hr.trace t ht).congr' (ha.mono fun j hj =>
    (two_error (R j) hj.1 hj.2 (hu j) (hv j) _ _).symm)
end Planar.OX
