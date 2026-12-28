import TCBounded

/-! An integrable test whose expectation is the distance minus the proposed deficit bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

def pairing (I : Set ℝ) (n : ℕ) (w l p X : ℝ → ℝ) (C t : ℝ) :=
  (mass I p (T I n w) * (X t*w t) - X t*p t) +
    C*(X t*(l t*w t) - referenceMean I n w l * (X t*w t))

variable {p : ℝ → ℝ}
namespace Model
variable (h : Model I n w l)
include h

theorem pairing_eval (hp : Good I n p) (hx : Fit I n X) (hm : mass I w X = 1) (C : ℝ) :
    IntegrableOn (pairing I n w l p X C) I ∧
    (∫ t in I,pairing I n w l p X C t) =
      mass I p (T I n w) - mass I p X - C * d I n w l X := by
  have hi := (hx.integrable h.dom h.wi).integrable
  have hj := (hx.integrable h.dom hp).integrable
  have hk := (hx.integrable h.dom h.good_l).integrable
  have h₀ : IntegrableOn (fun t => mass I p (T I n w) * (X t*w t) - X t*p t) I :=
    (hi.const_mul _).sub hj
  have h₁ : IntegrableOn (fun t => X t*(l t*w t) - referenceMean I n w l*(X t*w t)) I :=
    hk.sub (hi.const_mul _)
  refine ⟨h₀.integrable.add (h₁.integrable.const_mul _),?_⟩
  have he : referenceMean I n w l = mass I (fun t => l t*w t) (T I n w) := by
    apply integral_congr_ae
    filter_upwards with t
    ring
  unfold pairing
  rw [integral_add h₀ (h₁.integrable.const_mul C),integral_const_mul,
    integral_sub (hi.const_mul _) hj,integral_sub hk (hi.const_mul _),integral_const_mul,
    integral_const_mul,show (∫ t in I,X t*w t) = 1 from hm,he,h.deficit hx]
  unfold mass
  ring

theorem pairing_eq (p X : ℝ → ℝ) (C : ℝ) (ht : t ∈ I) :
    (X t / T I n w t) * dualCut I n w l (fun t => T I n w t*p t) C t =
      pairing I n w l p X C t := by
  have hp : 0 < T I n w t := div_pos (pow_pos (h.dom.pos _ ht) n) h.J_pos
  unfold dualCut adjustment pairing mass
  field_simp
  ring

theorem polar_bound (X : ℝ → ℝ) (ht : t ∈ I) :
    |T I n w t*charge I n w X t| ≤ T I n w t*w t/2 := by
  have hu : 0 < T I n w t := div_pos (pow_pos (h.dom.pos _ ht) n) h.J_pos
  rw [charge,abs_mul,abs_div,abs_mul,abs_of_pos hu,abs_of_pos (h.wp _ ht),
    abs_of_pos (by norm_num : (0:ℝ) < 2),polarity]
  split <;> simp [mul_div_assoc]

theorem exposed_eq (hx : Fit I n X) :
    mass I (charge I n w X) (T I n w) - mass I (charge I n w X) X = D I n w X := by
  exact (h.exposed hx hx).2.mpr (Eventually.of_forall fun _ => polarity_eq _)

end Model

end Planar.TF

