import IDEMask
import ICWMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}

def fit (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n)) (b : ℝ) (x : Space n) :=
  value n s (σ n) C (YJ.residual K F b x)

def joint (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n)) :=
  sInf {v | ∃ b x, v=fit s K F C b x}

theorem free_le (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) (b : ℝ) (x : Space n) :
    YJ.fitScore s K F b x ≤ fit s K F C b x :=
  (free hn hs (YJ.residual_int h b x) hC).1

theorem joint_le (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) (b : ℝ) (x : Space n) :
    joint s K F C ≤ fit s K F C b x := by
  refine csInf_le ⟨YJ.joint s K F,?_⟩ ⟨b,x,rfl⟩
  rintro _ ⟨b,x,rfl⟩
  exact (YJ.joint_le h hs b x).trans (free_le h hn hs hC b x)

theorem payoff_limit (h : Motion K S H d F) (s c : ℝ) (C : Set (Dir n))
    {B : ℕ → ℝ} {X : ℕ → Space n} (hb : Tendsto B atTop (𝓝 b)) (hx : Tendsto X atTop (𝓝 x))
    (ht : Tendsto (fun i => QC.cost K F (B i) (X i)) atTop (𝓝 (QC.cost K F b x))) :
    Tendsto (fun i => payoff n s c (YJ.posMass K F (B i) (X i))
      (YJ.minus ((σ n).restrict Cᶜ) (YJ.residual K F (B i) (X i)))
      (contactMass (σ n) C (YJ.residual K F (B i) (X i)))) atTop
      (𝓝 (payoff n s c (YJ.posMass K F b x) (YJ.minus ((σ n).restrict Cᶜ) (YJ.residual K F b x))
        (contactMass (σ n) C (YJ.residual K F b x)))) := by
  have hh := (hb.const_mul (volume.real K*n)).const_sub (∫ ω, power K ω*F ω ∂σ n)
  simp only [payoff,(YJ.masses h _ _).1]
  exact ((((ht.add hh).div_const _).mul_const _).add
    ((ICW.mass_limit h Cᶜ hb hx).mul_const _)).add ((ICW.mass_limit h C hb hx).mul_const _)

end Planar.IGM