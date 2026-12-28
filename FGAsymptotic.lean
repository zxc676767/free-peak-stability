import FGExpansion
import FGBigO

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

open ND Dimension

/-- Big-O forms of the normalized peak and varentropy expansions. -/
theorem asymptotic (hs : 0 < 1+((m+2:ℕ):ℝ)*s)
    (x z V₀ : ℝ) (a : ℕ → ℝ) (f : ℝ → Space (m+2) → ℝ)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f t) ∧ ∀ y > 0,
      volume.real (level (f t) y) = V₀*poly m x z a t (T s y)) :
    ((fun t => M (f t)*V₀*J (m+2) s 0 - 1 +
      ((↑(m+2:ℕ):ℝ)*x*J (m+1) s 0/J (m+2) s 0)*t)
        =O[𝓝[>] (0:ℝ)] (fun t => t^2)) ∧
    ((fun t => V.errorV s (f t)-(x^2-z)*t^2) =O[𝓝[>] (0:ℝ)] (fun t => t^3)) := by
  constructor
  · let A := (↑(m+2:ℕ):ℝ)*x*J (m+1) s 0
    let R := rest m s a
    let B (t : ℝ) := (↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*J m s 0+t*R t 0
    let W (t : ℝ) := series m s x z R t 0
    have hr : DifferentiableAt ℝ (fun t => R t 0) 0 := rest_diff m s a 0
    have hB : DifferentiableAt ℝ B 0 := by unfold B;fun_prop
    have hW : DifferentiableAt ℝ W 0 := by unfold W series;fun_prop
    have hw : W 0 = J (m+2) s 0 := by simp [W,series]
    have hn : 0 < W 0 := hw.symm ▸ J_pos hs
    have hG : DifferentiableAt ℝ (fun t => -(A+t*B t)/W t) 0 := by
      apply DifferentiableAt.div _ hW hn.ne'
      fun_prop
    have he := times_power (F:=fun t => M (f t)*V₀*J (m+2) s 0-1) (b:=-(A/J (m+2) s 0))
      1 hG (by simp [hw,neg_div]) (by
        filter_upwards [peak_mass hs x z V₀ a f hf] with t ht
        change M (f t)*V₀*W t = 1 at ht
        have hp := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
        rw [pow_one,← mul_div_assoc,eq_div_iff hp]
        have heq : W t = J (m+2) s 0 + t*A + t^2*B t := by unfold W A B series;ring
        linear_combination J (m+2) s 0*ht - heq)
    simpa only [A,pow_one,neg_mul,sub_neg_eq_add] using he
  refine (series_bound hs x z (rest_diff m s a)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf] with t ht
  rw [(volume_rules (P:=poly m x z a t ∘ T s) (by omega) hs ht.1 ht.2).2,vgap,vgap,
    poly_moment hs x z a t (by decide : 0 ≤ 2),poly_moment hs x z a t (by decide : 1 ≤ 2),
    poly_moment hs x z a t (by decide : 2 ≤ 2)]

end Planar.FG
