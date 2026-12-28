import JWFace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def radialMean (l : ℝ → ℝ) := ∫ r, R 2 r * l r ∂unit
def radialFee (d : ℝ) (l : ℝ → ℝ) := ∫ r, R 2 r * fee d (l r) ∂unit

theorem total_cost {l : ℝ → ℝ} (hl : Ray l) (c d : ℝ) :
    rayCost c d l = radialFee d l - c*(d-3*radialMean l) := by
  have h : (fun r => R 2 r * excess c d (l r)) =
      fun r => R 2 r * fee d (l r) - ((c*d)*R 2 r-(3*c)*(R 2 r*l r)) := by
    ext r
    unfold excess
    ring
  have hi : Integrable (fun r => (c*d)*R 2 r-(3*c)*(R 2 r*l r)) unit :=
    ((R_int 2).const_mul _).sub (hl.integrable.const_mul _)
  rw [rayCost,h,integral_sub (hl.cost_int d) hi,
    integral_sub ((R_int 2).const_mul _) (hl.integrable.const_mul _),
    integral_const_mul,integral_const_mul,R_mass (by decide : 0 < 2)]
  unfold radialFee radialMean
  ring

def bias : ℝ := 61/1000

theorem face_prices :
    (∀ d l, X*d ≤ excess bias d l) ∧
    (∀ d l, Y*d ≤ excess bias d l) ∧
    (∀ d l, Z1*d ≤ excess bias d l) ∧
    (∀ d l, Ray l → X*d ≤ radialFee d l - bias*(d-3*radialMean l)) ∧
    (∀ d l, Ray l → Y0*d ≤ radialFee d l - bias*(d-3*radialMean l)) ∧
    (∀ d l, Ray l → Z0*d ≤ radialFee d l - bias*(d-3*radialMean l)) := by
  obtain ⟨s,t,r,hs,ht,hr,eqs,eqt,eqr,hbox,_⟩ := example_three
  rw [neg_div] at eqt eqr
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hbox
  have hz : -mass2 r ≤ X := by have he := zero_face hr (by rw [neg_div];exact eqr);unfold X;linarith
  refine ⟨fun d l => ordinary (c:=bias) hs eqs ht eqt h1 h2,
    fun d l => ordinary (c:=bias) hs eqs ht eqt h3 h4,
    fun d l => ordinary (c:=bias) hs eqs ht eqt h5 h6,?_,?_,?_⟩
  · intro d l hl
    rw [← total_cost hl]
    exact zero_face_bound hl hs ht hr eqs eqt eqr hz h2
  · intro d l hl
    rw [← total_cost hl]
    exact zero_face_bound hl hs ht hr eqs eqt eqr h7 h8
  · intro d l hl
    rw [← total_cost hl]
    exact zero_face_bound hl hs ht hr eqs eqt eqr h9 h10
end Planar.JW
