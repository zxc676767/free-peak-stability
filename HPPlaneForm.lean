import FGUnique

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

/-- A symmetric real bilinear pairing with at most one positive direction.
For mixed area the linear functional can be taken to be the constant Fourier
coefficient. No spectral gap or Cauchy--Schwarz inequality is assumed. -/
structure Form (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ X Y, B X Y = B Y X
  time : V →ₗ[ℝ] ℝ
  slice : ∀ W, time W = 0 → B W W ≤ 0

namespace Form

variable (A : Form V)

def Radical (W : V) := ∀ Z, A.B W Z = 0

theorem quad (X Y : V) (a : ℝ) :
    A.B (X-a • Y) (X-a • Y) = A.B X X-2*a*A.B X Y+a^2*A.B Y Y := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,A.symm Y X]
  ring

theorem tangent (hk : A.B K K = 1) (hw : A.B W K = 0) : A.B W W ≤ 0 := by
  have ht : A.time K ≠ 0 := fun h => by linarith only [hk,A.slice _ h]
  have hn := A.slice (W-(A.time W/A.time K) • K) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self])
  rw [A.quad,hw,hk] at hn
  linarith only [hn,sq_nonneg (A.time W/A.time K)]

theorem null_iff (hk : A.B K K = 1) (hw : A.B W K = 0) :
    A.B W W=0 ↔ A.Radical W := by
  refine ⟨?_,fun h => h W⟩
  intro h Z
  let R := Z-A.B Z K • K
  have hr : A.B R K=0 := by simp [R,hk]
  have he : A.B R W = A.B W Z := by rw [A.symm];simp [R,hw]
  by_contra hn
  let z := (A.B R R-1)/(2*A.B W Z)
  have hv : A.B (R-z • W) K = 0 := by simp [hr,hw]
  have hx := A.tangent hk hv
  rw [A.quad,he,h] at hx
  have hy := div_mul_cancel₀ (A.B R R-1) (show 2*A.B W Z ≠ 0 from mul_ne_zero (by norm_num) hn)
  change z*(2*A.B W Z) = _ at hy
  linarith only [hx,hy]

theorem cs (hk : A.B K K = 1) (hu : A.B U K=0) (hw : A.B W K=0) :
    A.B U W ^ 2 ≤ A.B U U * A.B W W := by
  rcases (A.tangent hk hw).eq_or_lt with hz|hz
  · rw [hz,A.symm U W,(A.null_iff hk hw).mp hz U]
    simp
  have h : A.B (U-(A.B U W/A.B W W) • W) K = 0 := by simp [hu,hw]
  have hl := A.tangent hk h
  rw [A.quad] at hl
  have he : (A.B U U-2*(A.B U W/A.B W W)*A.B U W+(A.B U W/A.B W W)^2*A.B W W)*A.B W W =
      A.B U U*A.B W W - A.B U W^2 := by
    field_simp [hz.ne]
    ring
  have hh := mul_nonneg_of_nonpos_of_nonpos hl hz.le
  rw [he] at hh
  exact sub_nonneg.mp hh

theorem tilt (hk : A.B K K=1) (hu : A.B U K = 0) (hw : A.B W K = 0)
    (ht : 0 < t) (he : -A.B U U ≤ 1) (hm : -A.B W W ≤ t^2) :
    -A.B U W ≤ t ∧
    (-A.B U W=t ↔ -A.B U U=1 ∧ -A.B W W=t^2 ∧ A.Radical (W-t • U)) := by
  have h : A.B (W-t • U) K = 0 := by simp [hu,hw]
  have hx := A.tangent hk h
  have hy := A.quad W U t
  rw [A.symm W U] at hy
  have ht' := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ht
    linarith only [hx,hy,hm,ht']
  · intro hz
    have hz' : -A.B U W*t = t*t := congrArg (fun z => z*t) hz
    refine ⟨?_,?_,(A.null_iff hk h).mp ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
      linarith only [hx,hy,hm,ht',hz']
    · linarith only [hx,hy,hm,ht',hz']
    linarith only [hx,hy,hm,ht',hz']
  rintro ⟨hh,hh',hn⟩
  have hz := hn U
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,A.symm W U] at hz
  linear_combination -hz + t*hh

end Form

end Planar.HP
