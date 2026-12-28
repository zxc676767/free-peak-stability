import ICZLaw
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


theorem deviation_bound (q r h : ℝ) :
    ∀ x>0, |(|(x-q)*r-h|)| ≤ |q*r+h| + |r| * x := by
  intro x hx
  rw [abs_abs,show (x-q)*r-h = r*x-(q*r+h) by ring,add_comm |q*r+h|]
  simpa only [abs_mul,abs_of_pos hx] using abs_sub (r*x) (q*r+h)

theorem normalized_fee (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r h : ℝ) :
    star n s (fun x => |(x-q n s)*r-h|) =
    fee (n-1) (s/(1+s)) (factor n s*r) h := by
  rw [star_law hn hs (by fun_prop) (deviation_bound _ _ _),fee]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  dsimp only
  rw [←mean_eq hn hs]
  ring_nf

theorem fee_kernel (hn : 1<n) (s r h : ℝ) {ξ : ℝ} (hx : 0<ξ) (hy : 0<y) :
    ((n:ℝ)-1)*ξ^(n-2) * (w n s y *
      |((T s y)⁻¹-q n s)*r-((n:ℝ)/((n:ℝ)-1)*ξ*(h+q n s*r)-q n s*r)|) =
    kernel n s (fun x => |(x-q n s)*r-h|) ξ y := by
  have hp := T_pos s hy
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hm := sub_pos.mpr hn'
  have he : ((T s y)⁻¹-q n s)*r-((n:ℝ)/((n:ℝ)-1)*ξ*(h+q n s*r)-q n s*r) =
      ((n:ℝ)/((n:ℝ)-1)*ξ)*((invRad n (ξ*T s y)-q n s)*r-h) := by
    rw [invRad]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0<(n:ℝ)/((n:ℝ)-1)*ξ),
    kernel,show n-1=n-2+1 by omega,pow_succ]
  field_simp
  ring

/-- Averaging the ordinary fee over the unweighted boundary ray law
gives a single lower-dimensional fee, for every intercept and every sign of r. -/
theorem fee_star (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r h : ℝ) :
    (∫ ξ in Ioc (0:ℝ) 1, ((n:ℝ)-1)*ξ^(n-2)*
      YH.fee n s r ((n:ℝ)/((n:ℝ)-1)*ξ*(h+YH.q n s*r)-YH.q n s*r)) =
    YH.fee (n-1) (s/(1+s)) (factor n s*r) h := by
  rw [←normalized_fee hn hs r h,star,raw,←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ hx
  dsimp only [fee]
  rw [←mul_div_assoc,←integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => fee_kernel hn s r h hx.1 hy)

end Planar.ICZ
