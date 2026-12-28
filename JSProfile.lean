import JSSign

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def profile (s : ℝ) (f : Space n → ℝ) := BP.radius s f ∘ T s
def target (n : ℕ) (s : ℝ) := (normC n s)^(1/(n:ℝ))
def slope (s u v : ℝ) (F : ℝ → ℝ) := (F v-F u)/(T s v-T s u)
def offset (s u v : ℝ) (F : ℝ → ℝ) := F u / slope s u v F - T s u
def model (s k c : ℝ) := fun y => k * BP.high s c y

theorem target_pos (hs : 0<1+(n:ℝ)*s) : 0<target n s :=
  Real.rpow_pos_of_pos (tilted_exact hs).1 _

theorem profile_arc (hf : Law s f) (hn : 0<n) : Arc s (profile s f) := by
  have he : profile s f = fun x => (M f)^(1/(n:ℝ))*rad f x := by
    ext x
    rw [profile,Function.comp_apply,BP.radius,K_T,Real.mul_rpow hf.M_eq.1.le measureReal_nonneg]
    rfl
  rw [he]
  exact (rad_arc hf hn).mul (Real.rpow_pos_of_pos hf.M_eq.1 _)

theorem profile_pow (hf : Law s f) (hn : 0<n) (y : ℝ) :
    profile s f y^n=M f*volume.real (level f y) := by
  rw [profile,Function.comp_apply,radius_power hf hn,K_T]

theorem profile_tilt (hf : Law s f) (hn : 0<n) :
    ∀ y > 0, tilt (sampling f) (information f) y=profile s f y^n :=
  fun y _ => (tilt_info hf y).trans (profile_pow hf hn y).symm

theorem profile_mass (hf : Law s f) (hn : 0<n) : moment n (profile s f) 0=1 :=
  (pR_mass_eq n s (BP.radius s f)).symm.trans (pR_mass hf hn).2

theorem profile_mom (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    BL.mean f=avg n (profile s f) ∧ BL.variance f=BP.var n (profile s f) :=
  BL.moments hf hn hs (fun y _ => by
    rw [profile_mass hf hn,div_one]
    exact (profile_pow hf hn y).symm)

theorem offset_nn (h : Arc s F) (hu : 0<u) (hv : u<v) (hk : 0<slope s u v F) :
    0≤offset s u v F := by
  rw [offset,sub_nonneg,le_div_iff₀ hk,slope,← mul_div_assoc,
    div_le_iff₀ (sub_pos.mpr (T_strict s hv))]
  linarith only [h.ratio u v hu hv]

theorem secant_cross (h : Arc s F) (hu : 0<u) (hv : u<v) (hk : 0<slope s u v F) :
    Cross s u v F (model s (slope s u v F) (offset s u v F)) := by
  refine ⟨hu,hv,h,(high_arc s (offset_nn h hu hv hk)).mul hk,?_,?_,V.Cmp.bends h _ _⟩
  · rw [model,BP.high,offset,add_sub_cancel,mul_div_cancel₀ _ hk.ne']
  have he : slope s u v F*(T s v-T s u)=F v-F u :=
    div_mul_cancel₀ _ (sub_pos.mpr (T_strict s hv)).ne'
  rw [model,BP.high,offset]
  linarith only [he,mul_div_cancel₀ (F u) hk.ne']

end Planar.JS
