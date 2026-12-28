import PDFull
import ORDiagonal
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

def Achieved (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (r : ℝ) (L : ℝ → ℝ) : Prop :=
  IntegrableOn (weighted s L) (Ioi 0) ∧
  ∃ G : ℕ → Space 2 → ℝ, (∀ᶠ j in atTop, Law s (G j) ∧
    BL.mean (G j)=Center.mu 2 s ∧ M (G j)=M (F j)*Real.exp (clockShift s u v F r j)) ∧
    Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 (objective s L))

theorem trial (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j)
    (hg : ∀ᶠ j in atTop, ∃ g, Matches s u v F P D l d r j g)
    (hl : Samples (testCost s u v F P D l d) L)
    (hb : ∀ᶠ j in atTop, ∀ g, Matches s u v F P D l d r j g →
      ∀ y : ℝ, 0<y → y≠ -clockShift s u v F r j →
      M (F j)/rate s F j * HG.delta (family s u v (level (F j) u) (level (F j) v) y)
        (HI.slice g (M (F j)) y) ≤ C*(1+T s y)^2) :
    Achieved s u v F r L := by
  obtain ⟨G,hG⟩ := OR.choose_eventual (fun j g => Matches s u v F P D l d r j g) hg
  have hdom : Dominated s u v F G r C := by
    filter_upwards [hb,hG] with j h₁ h₂
    exact h₁ _ h₂
  exact ⟨(positive hs h hf hd hG hl hdom).1,G,
    hG.mono fun _ hj => ⟨hj.1,hj.2.1,hj.2.2.1⟩, comparison hs h hf hd hG hl hdom⟩

theorem Achieved.nonneg (ha : Achieved s u v F r L) : 0≤objective s L := by
  obtain ⟨_,G,_,ht⟩ := ha
  exact ge_of_tendsto ht (Eventually.of_forall fun j =>
    div_nonneg (FP.tv_nonneg _ _) (Real.sqrt_nonneg _))

def Upper (s : ℝ) (F : ℕ → Space 2 → ℝ) (a : ℝ) :=
  ∀ c, a<c → ∀ᶠ j in atTop, FP.dist s (F j)/rate s F j<c

theorem Achieved.upper (ha : Achieved s u v F r L) : Upper s F (objective s L) := by
  obtain ⟨_,G,hG,ht⟩ := ha
  intro c hc
  filter_upwards [hG,ht.eventually_lt_const hc] with j hj hj'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (FP.upper hj.1 hj.2.1)
    (Real.sqrt_nonneg _)) hj'
end Planar.PD
