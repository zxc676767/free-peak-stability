import BCLBase
import BCLSeparate

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BCL
open Dimension NP YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ} {x : Space (n+1)}


def residuals (l : ι → Dual (n+1)) (h g : ι → ℝ) :=
  {y | ∃ β x, y = g-shift l h β x}

omit [Fintype ι] in
theorem residual_convex (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    Convex ℝ (residuals l h g) := by
  rintro _ ⟨b,x,rfl⟩ _ ⟨d,y,rfl⟩ u v _ _ huv
  refine ⟨u*b+v*d, u • x + v • y,?_⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,shift,map_add,map_smul]
  linear_combination g i * huv

omit [Fintype ι] in
theorem scale_shift (l : ι → Dual (n+1)) (h : ι → ℝ) (β : ℝ)
    (x : Space (n+1)) (r : ℝ) : shift l h (r*β) (r • x) = r • shift l h β x := by
  ext i
  simp only [shift,Pi.smul_apply,map_smul,smul_eq_mul]
  ring

omit [Fintype ι] in
theorem annihilate {L : (ι → ℝ) →L[ℝ] ℝ} {d : ℝ}
    (hb : ∀ y∈residuals l h g, d ≤ L y) (β : ℝ) (x : Space (n+1)) :
    L (shift l h β x)=0 := by
  by_contra he
  let r := (L g-d+1)/L (shift l h β x)
  have hu := hb _ ⟨r*β,r • x,rfl⟩
  rw [scale_shift,map_sub,map_smul,smul_eq_mul,show r*L (shift l h β x)=L g-d+1 from
    div_mul_cancel₀ _ he] at hu
  linarith only [hu]

theorem balances {L : (ι → ℝ) →L[ℝ] ℝ} {d : ℝ}
    (hb : ∀ y∈residuals l h g, d ≤ L y)
    (he : ∀ y, L y = ∑ i, m i*a i*y i) :
    (∀ x, ∑ i, m i*a i*l i x=0) ∧ ∑ i, m i*a i*h i=0 := by
  constructor
  · intro x
    simpa only [he,shift,zero_mul,add_zero] using annihilate hb 0 x
  simpa only [he,shift,map_zero,one_mul,zero_add] using annihilate hb 1 0

theorem inf_le (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    (⨅ b, ⨅ y, bill s l h g m c b y) ≤ bill s l h g m c β x := by
  have hb (b) (y) : 0 ≤ bill s l h g m c b y := nonneg hn hs hc hm g b y
  refine le_trans (ciInf_le ?_ β) (ciInf_le ?_ x)
  · refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact le_ciInf (hb b)
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact hb β y

end Planar.BCL