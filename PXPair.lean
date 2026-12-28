import PXEquality

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

open NP NJ ND JS
variable {x : Space 2} {u v q : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2} {U : Dual 2 → ℝ}


open Curve

theorem tilt_act {S : KG.Profile A} (h : Parallel S d p g) (e : KG.E ≃L[ℝ] Space 2)
    (U : Dual 2 → ℝ) :
    (∫ ω, OC.act (carrier S) e (tilt S d) U ω ∂LP.base) =
      d*(U (OC.form e (1,0))+U (OC.form e (-1,0))) := by
  have he (ω : Index) : OC.act (carrier S) e (tilt S d) U ω =
      wall 3 d ω * U (OC.form e (1,0))+wall 2 d ω * U (OC.form e (-1,0)) := by
    obtain ⟨hl,hr,ha,hb⟩ := tilt_apply h ω
    simp only [OC.act,OC.angular,mul_add]
    rw [← mul_assoc,hr,← mul_assoc,hl,mul_left_comm (tilt _ _ ω) (U _),ha,
      mul_left_comm (tilt _ _ ω) (U _),hb,mul_zero,mul_zero,add_zero,add_zero]
  simp_rw [he]
  rw [integral_add ((wall_int _ _).mul_const _) ((wall_int _ _).mul_const _),
    integral_mul_const,integral_mul_const,wall_eval,wall_eval,mul_add]

theorem pair_response (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X U)
    (he : MeasurePreserving e volume volume) (he' : e (0,d)=b-a) (hd : 0<d)
    (hp : LH.Body (segment ℝ a b)) {S : KG.Profile (e ⁻¹' X)}
    (h : Parallel S d p g) (hR : 0<p+g) :
    OC.response s u v U (segment ℝ a b) =
      d*(U (OC.form e (1,0))+U (OC.form e (-1,0))) / OC.width s u v := by
  have hlim := tendsto_nhds_unique (OC.limit_view hs hr ht hp)
    (OC.converges hs hr ht (tilt_weight h hd hR) (tilt_test h hd he he' hp))
  rwa [tilt_act h] at hlim

theorem wall_equation {D W H : ℝ} (hD : 0<D) (hd : 0<d) (hw : W*d=2*p) :
    q*(d*H/D)=p ↔ 2*q*H=D*W := by
  rw [← mul_div_assoc,div_eq_iff hD.ne']
  constructor
  · intro h
    apply mul_right_cancel₀ hd.ne'
    linear_combination 2*h-D*hw
  · intro h
    linarith only [congrArg (fun a => a*d) h,congrArg (fun a => D*a) hw]

end Planar.PX
