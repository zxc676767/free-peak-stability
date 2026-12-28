import PMFiber
import PKMoments
import PIMass
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PS
open Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD
variable {G : Profile₂} {s u v p g k : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {l₀ : JD.Test PI.Z}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem unit_vol (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X) :
    volume.real (prof hk hz).body=1 := by
  change volume.real (center X z)=1
  rw [OP.center_vol]
  exact hl.2.2.2.2.2.2.1

theorem alpha_meas (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test PI.Z) :
    Measurable (PK.α s l₀) := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  exact l₀.meas.stronglyMeasurable.integral_prod_right'.measurable

theorem alpha_bound (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test PI.Z) (ω : Dir 2) :
    |PK.α s l₀ ω|≤1 := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  have hm : Measurable (fun y => l₀.f (ω,y)) := l₀.meas.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y => l₀.f (ω,y)) (LB.ν s) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using l₀.bd (ω,y))
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (integrable_const (1:ℝ))
    (fun y => l₀.bd (ω,y))).trans_eq ?_)
  simp

theorem height_nn (hx : x∈G.body) (ω : Dir 2) :
    0≤PG.density G (PI.height G x) ω := by
  rw [PG.density,PI.height_eq]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sup_mem (OD.solid G) hx _))

theorem pivot_bound (hs : 0<1+((2:ℕ):ℝ)*s) (hv : volume.real G.body=1) (hx : x∈G.body)
    (l₀ : JD.Test PI.Z) : |PK.pivot s G x l₀|≤1 := by
  have h₁ := PI.height_int G x
  have h₂ := PK.alpha_int hs l₀ h₁
  have he := PI.height_mass G x
  rw [hv,mul_one] at he
  rw [PK.pivot,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num),one_mul,← he]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono h₂.abs h₁ ?_
  intro ω
  have hn := height_nn hx ω
  change |PK.α s l₀ ω * PG.density G (PI.height G x) ω| ≤ _
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn (alpha_bound hs l₀ ω)

theorem center_meas (hs : 0<1+((2:ℕ):ℝ)*s) (G : Profile₂) (x : Space 2) (l₀ : JD.Test PI.Z) :
    Measurable (PK.centered s G x l₀) :=
  (alpha_meas hs l₀).sub measurable_const

theorem center_bound (hs : 0<1+((2:ℕ):ℝ)*s) (hv : volume.real G.body=1) (hx : x∈G.body)
    (l₀ : JD.Test PI.Z) : ∀ᵐ ω ∂σ 2, |PK.centered s G x l₀ ω|≤2 := by
  filter_upwards with ω
  exact (abs_sub _ _).trans ((add_le_add (alpha_bound hs l₀ ω)
    (pivot_bound hs hv hx l₀)).trans_eq (by norm_num))

end Planar.PS
