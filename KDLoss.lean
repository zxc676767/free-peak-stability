import KDUnit

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KG KA
variable {A B : Set E}
variable (S : KG.Profile A) (T : KG.Profile B) (R : KG.Profile (middle A B))

def Dens := loss (theta S T)
  (upper S S.width) (lower S S.width)
  (upper T (crossScale S T)) (lower T (crossScale S T))
  (upper R (midScale S T)) (lower R (midScale S T))

theorem dpos : 0 < dilation S T := div_pos S.pos T.pos

theorem theta_dil : theta S T = 1/(dilation S T+1) := by
  have hd := add_pos S.pos T.pos
  have ht := T.pos
  have he := add_pos (dpos S T) zero_lt_one
  unfold dilation at he
  unfold theta dilation
  field_simp

theorem int_middle :
    (∫ x, size R (midScale S T) x ∂μ) =
      4*(1-theta S T)^2*volume.real (middle A B) := by
  rw [int_size_eq,(mix_width S T R).2,theta_sub]
  unfold midScale
  have h := add_pos S.pos T.pos
  field_simp
  ring

theorem dens_int : Integrable (Dens S T R) μ :=
  (int_size R _).sub (((int_size S _).const_mul (1-theta S T)).add
    ((int_size T _).const_mul (theta S T)))

theorem dens_mean (ha : volume.real A=1) (hb : volume.real B=1) :
    (∫ x, Dens S T R x ∂μ) =
      (∫ x, size R (midScale S T) x ∂μ) - dilation S T := by
  have h1 := (int_size S S.width).const_mul (1-theta S T)
  have h2 := (int_size T (crossScale S T)).const_mul (theta S T)
  change (∫ x, size R (midScale S T) x - ((1-theta S T)*size S S.width x +
    theta S T*size T (crossScale S T) x) ∂μ) = _
  have hint : Integrable (fun x => (1-theta S T)*size S S.width x +
    theta S T*size T (crossScale S T) x) μ := h1.add h2
  rw [integral_sub (int_size R _) hint,integral_add h1 h2,integral_const_mul,
    integral_const_mul,int_size_eq S,int_size_eq T,ha,hb,theta_sub]
  have hs := S.pos
  have ht := T.pos
  have hd := add_pos hs ht
  congr 1
  unfold theta crossScale dilation
  field_simp
  ring
end Planar.KD
