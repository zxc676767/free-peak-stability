import TLMixtures

/-! Equality in terms of the lifted densities, and the likelihood
ratio of a single normalized clip. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension MT TS
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
open CX Ref

def lifted (n : ℕ) (s a y : ℝ) :=
  Real.exp (-y) * TF.U (interval s) n (weight s) a (Ref.T s y)

def LiftedMix (s : ℝ) (f : Space n → ℝ) (a θ : ℝ) : Prop :=
  ∀ y > 0, p (sampling f) (information f) y =
    θ * lifted n s a y + (1-θ) * p (Center.cube n) (Center.W n s) y

theorem lift_mix_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TF.Mix (interval s) n (weight s) (fun t => radius s f t^n) a θ ↔
      LiftedMix s f a θ := by
  constructor
  · intro he y hy
    have hh := he (Ref.T s y) (MT.T_mem _ hy)
    dsimp only at hh
    rw [← pR_eq hf hn,pR,hh,lifted,T_eq hs,reference_density hs hy]
    ring
  intro he t ht
  obtain ⟨y,hy,rfl⟩ := reach ht.1 ht.2
  have hh := he y hy
  rw [← pR_eq hf hn,pR,lifted,reference_density hs hy] at hh
  dsimp only
  rw [T_eq hs]
  apply mul_left_cancel₀ (Real.exp_pos (-y)).ne'
  rw [hh]
  ring

theorem lifted_zero (n : ℕ) (s y : ℝ) : lifted n s 0 y = Real.exp (-y) := by
  simp [lifted,TF.U,clip_mass (s:=s) (mem_insert _ _),TF.clip,shape,BP.unit_moment]

theorem lifted_eq (hf : Law s f) (hn : 0 < n) (ha : a ∈ insert 0 (interval s))
    (hp : BL.ProfileOf f (shape s a)) (hy : 0 < y) :
    p (sampling f) (information f) y = lifted n s a y := by
  rw [← pR_eq hf hn,pR,lifted]
  exact congrArg (Real.exp (-y) * ·) (((shape_iff hf hn ha).mp hp) (MT.T_mem s hy))

theorem lifted_ratio (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ interval s) (hy : 0 < y) :
    lifted n s a y / p (Center.cube n) (Center.W n s) y =
      min 1 ((a / Ref.T s y)^n) / F n s a := by
  have hc := (tilted_exact hs).1
  have hm := BP.mass_pos (low_arc s ha.1) hs
  have ht := T_pos s hy
  have he : min 1 ((a / Ref.T s y)^n) = (BP.low s a y)^n / (Ref.T s y)^n := by
    rw [div_pow,BP.low]
    rcases le_total (Ref.T s y) a with h|h
    · rw [min_eq_left h,div_self (pow_pos ht _).ne',min_eq_left]
      exact (one_le_div (pow_pos ht _)).mpr (pow_le_pow_left₀ ht.le h _)
    rw [min_eq_right h,min_eq_right]
    exact (div_le_one (pow_pos ht _)).mpr (pow_le_pow_left₀ ha.1.le h _)
  rw [he,lifted,TF.U,clip_mass (mem_insert_of_mem _ ha),
    ← shape_pow (mem_insert_of_mem _ ha) hy,shape,if_neg ha.1.ne',reference_density hs hy,
    cdf_moment hn hs ha]
  field_simp
  ring

end Planar.TL
