import ODTrack
import LZRealize
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

def slice (K : Profile₂) (t : ℝ) (a : Dual 2 → ℝ) :=
  {x | ∀ p : Dual 2, p x ≤ supVal K.body p+t*a p}

theorem cut {a : Dual 2 → ℝ} {t : ℝ} (ht : 0<t) (hA : 0≤A) (hs : t*A<1/2)
    (hc : Continuous a) (hh : ∀ p, ∀ r : ℝ, 0<r → a (r • p)=r*a p)
    (hb : ∀ p∈bodyPolar K.body, |a p|≤A) :
    ∃ H : Profile₂, H.body=slice K t a ∧ Perturb K H A t (fun p _ => a p) := by
  obtain ⟨R,hR⟩ := K.hk.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 3*(|R|+1)
  have hd : 0<D := by unfold D; positivity
  have hu : K.body ⊆ closedBall 0 (D/3) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have h : ‖x‖≤R := hR x hx
    unfold D
    linarith only [h,le_abs_self R]
  obtain ⟨H,he,h⟩ := LZ.realize K D A t (fun p _ => a p) hd ht hA hs hu
    (fun p _ => concaveOn_const _ (convex_closedBall _ _))
    (hc.comp continuous_fst) (fun p hp _ _ => hb p hp)
  refine ⟨H,?_,h⟩
  rw [he]
  ext x
  constructor
  · intro hx p
    by_cases hz : p=0
    · subst p
      have ha := hh 0 2 (by norm_num)
      obtain ⟨y,_,hy,_⟩ := sup_bound (solid K) 0
      rw [smul_zero] at ha
      simp [hy,show a 0=0 by linarith]
    obtain ⟨r,hr,hp,hq⟩ := normalized K hz
    have hi := hx.2 _ hp
    change r*p x ≤ 1+t*a (r • p) at hi
    rw [hh _ _ hr,← hq,OC.sup_smul (solid K) p hr] at hi
    exact le_of_mul_le_mul_left (by linarith only [hi]) hr
  intro hx
  have he (p) (hp : p∈bodyPolar K.body) : p x ≤ 1+t*a p := by
    obtain ⟨y,hy,hv,_⟩ := sup_bound (solid K) p
    exact (hx p).trans (by rw [hv];gcongr;exact hp _ hy)
  refine ⟨?_,he⟩
  have hi : (1/2:ℝ) • x ∈ interior K.body := by
    by_contra hh'
    obtain ⟨p,hp,hy,_⟩ := touch K.hc K.hi hh'
    rw [map_smul,smul_eq_mul] at hy
    linarith only [hy,he p hp,hs,mul_le_mul_of_nonneg_left (abs_le.mp (hb p hp)).2 ht.le]
  have hl := mem_closedBall_zero_iff.mp (hu (interior_subset hi))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hl
  linarith only [hl,hd]

end Planar.OD
