import TFMix
import MVProfiles
import MKCount

/-! In dimension one every normalized mixture is an admissible profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

open MT.Var

theorem mix_adm (h : Model I 1 w l) (ha : a ∈ insert 0 I) (hθ : θ ∈ Icc (0:ℝ) 1) :
    let R := fun t => θ*U I 1 w a t + (1-θ)*T I 1 w t
    Adm I R ∧ mass I w R = 1 := by
  have ht : Adm I (fun t => t) :=
    ⟨fun t ht => (h.dom.pos t ht).le,fun _ _ _ _ e => e,h.dom.convex,
      fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  have hu : Adm I (clip 1 a) := by
    unfold clip
    rcases mem_insert_iff.mp ha with rfl|ha
    · simp only [↓reduceIte]
      refine ⟨fun _ _ => zero_le_one,fun _ _ _ _ _ => le_rfl,h.dom.convex,?_⟩
      intro x _ y _ b c _ _ he
      simp only [smul_eq_mul,mul_one,he,le_refl]
    simp only [if_neg (h.dom.pos _ ha).ne',pow_one]
    exact kernel_adm h.dom (h.dom.pos _ ha).le
  have ht' : Adm I (T I 1 w) := by
    unfold T
    simp only [pow_one,div_eq_inv_mul]
    exact adm_mul (inv_pos.mpr h.J_pos).le ht
  have hu' : Adm I (U I 1 w a) := by
    unfold U
    simp only [div_eq_inv_mul]
    exact adm_mul (inv_pos.mpr (h.mass_pos ha)).le hu
  refine ⟨adm_add (adm_mul hθ.1 hu') (adm_mul (sub_nonneg.mpr hθ.2) ht'),?_⟩
  have he : (fun t => (θ*U I 1 w a t + (1-θ)*T I 1 w t)*w t) =
      (fun t => θ*(U I 1 w a t*w t) + (1-θ)*(T I 1 w t*w t)) := by
    funext t; ring
  rw [mass,he,integral_add ((h.U_int a).integrable.const_mul θ)
    (h.T_int.integrable.const_mul (1-θ)),integral_const_mul,integral_const_mul]
  change θ*mass I w (U I 1 w a) + (1-θ)*mass I w (T I 1 w) = _
  rw [h.U_mass ha,h.T_mass]
  ring

end Planar.TF
