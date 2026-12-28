import OPPad
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}

theorem centered_nu (hk : PR.Solid K) (hz : z∈interior K) :
    nu (NJ.center K z) 0 =ᵐ[σ n] nu K z := by
  have hg := center_body hk z
  have h₀ := center_zero hz
  filter_upwards [sphere_touch hg h₀,LD.normal_ae (prof hk hz)] with ω hp hω
  have hu := (touch_iff (ω:=ω) hg h₀ zero_lt_one (p:=nu (NJ.center K z) 0 ω)).mpr
    (by rwa [one_smul])
  conv_rhs =>
    unfold nu
    rw [dif_pos (And.intro hk hz)]
  apply hω.2
  let p := nu (NJ.center K z) 0 ω
  change p ∈ KY.bodyPolar (NJ.center (NJ.center K z) 0) ∧
    (gauge (NJ.center (NJ.center K z) 0) ω.1)⁻¹ * p ω.1=1 at hu
  rw [center_id] at hu
  exact hu

theorem blend_support (ha : PR.Solid A) (hc : PR.Solid C)
    (h : Padded A B C z w r R) (hp : Touch (NJ.center C z) x p) :
    2*(supVal (blend A C z w) p-1)=supVal A p-p w-supVal C p := by
  have ht := sup_midpoint (center_body ha (z+w)) h.pair.c h.pair.a rfl p
  have hh := hp.support
  rw [center_sup hc] at hh
  rw [center_sup ha,center_sup hc,map_add] at ht
  linarith only [ht,hh]

theorem blend_ratio (ha : PR.Solid A) (hc : PR.Solid C)
    (h : Padded A B C z w r R) (hp : Touch (NJ.center C z) x p) (hδ : 0<δ) :
    (supVal (blend A C z w) p-1)/(δ/2)=change A C w δ p := by
  rw [change,← blend_support ha hc h hp]
  field_simp
  ring

theorem blend_error (ha : PR.Solid A) (hc : PR.Solid C)
    (hk : PR.Solid K) (hz : z∈interior K) (hc' : z∈interior C)
    (h : Padded A B C z w r R) (hδ : 0<δ) (W : Edge n) :
    (∫ ω, |(supVal (blend A C z w) (nu (NJ.center C z) 0 ω)-1)/(δ/2) -
      nu (NJ.center K z) 0 ω (W ω)| ∂σ n) =
      ∫ ω, supportError A C K w z δ W ω ∂σ n := by
  apply integral_congr_ae
  filter_upwards [centered_nu hk hz,centered_nu hc hc',
    sphere_touch h.pair.c h.pair.c0] with ω hω hω' hp
  rw [blend_ratio ha hc h hp hδ,hω,hω']
  rfl

theorem centered_factor {W : Edge n} (hk : PR.Solid K) (hz : z∈interior K)
    (hf : Factored (NJ.center K z) 0 W) : Factored K z W := by
  obtain ⟨U,hU,hi,he⟩ := hf
  refine ⟨U,hU,?_,?_⟩
  · rwa [← Measure.map_congr (centered_nu hk hz)]
  filter_upwards [centered_nu hk hz,he] with ω hω hu
  rwa [← hω]

theorem centered_out (hc : C ⊆ closedBall 0 R) (z : Space n) :
    NJ.center C z ⊆ closedBall 0 (R+‖z‖) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hh := mem_closedBall_zero_iff.mp (hc (show z+x∈C from hx))
  exact (show ‖x‖≤‖z+x‖+‖z‖ by simpa using norm_sub_le (z+x) z).trans (by gcongr)

end Planar.OP
