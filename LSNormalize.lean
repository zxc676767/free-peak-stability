import LSScale
import LSVolume
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}


theorem normalize (hn : 0<n) : LT.Normalize n := by
  obtain ⟨z,r,hr,hi⟩ := box_ball hn
  obtain ⟨a,ha,b,hb,hb'⟩ := radius_range hn hr z
  refine ⟨a*r,by positivity,b*((n:ℝ)+‖z‖),by positivity,?_⟩
  intro C hc hl hu
  obtain ⟨p,hp⟩ := origin hc
  let D := (fun x => x-p) '' C
  have hv : Convex ℝ D := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
    refine ⟨_,hc.convex hx hy ha hb he,?_⟩
    rw [show b=1-a by linarith only [he]]
    module
  obtain ⟨e,he,hs⟩ := fit hn (hc.compact.image (continuous_id.sub continuous_const)) hv hp
  obtain ⟨d,hd,f,hf,hm⟩ := adjust hn e
  have he' : d^n*volume.real (e '' D) = volume.real C := scale_volume e f p hd hf hm
  obtain ⟨hd₁,hd₂⟩ := hb' (e '' D) d hd (hi.trans he) hs (hl.trans_eq he'.symm)
    (he'.trans_le hu)
  refine ⟨f,hm,-f p - d • z,?_⟩
  have heq : (fun x => -f p - d • z + f x) '' C =
      (fun x => d • (x-z)) '' (e '' D) := by
    unfold D
    rw [image_image,image_image]
    apply congrArg (fun g : Space n → Space n => g '' C)
    funext x
    rw [smul_sub,← hf,map_sub]
    abel
  rw [heq]
  constructor
  · intro x hx
    rw [mem_ball,dist_zero_right] at hx
    refine ⟨d⁻¹ • x+z,he (hi ?_),?_⟩
    · rw [mem_ball,dist_eq_norm_sub,add_sub_cancel_right,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hd.le),inv_mul_lt_iff₀ hd]
      exact hx.trans_le (mul_le_mul_of_nonneg_right hd₁ hr.le)
    · dsimp only
      rw [add_sub_cancel_right,smul_inv_smul₀ hd.ne']
  · rintro _ ⟨x,hx,rfl⟩
    have hu' := hs hx
    rw [mem_closedBall,dist_zero_right] at hu'
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul hd₂ ((norm_sub_le _ _).trans (add_le_add hu' le_rfl))
      (norm_nonneg _) hb.le

end Planar.LS
