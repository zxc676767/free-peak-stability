import OPTruncate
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


theorem Padded.inside (h : Padded A B C z w r R) : z∈interior C := by
  have he := h.pair.c0
  rw [center_int,NJ.center,mem_preimage,add_zero] at he
  exact he

theorem Padded.nu_touch (h : Padded A B C z w r R) (hc : PR.Solid C)
    (hz : z∈interior C) :
    ∀ᵐ ω ∂σ n, Touch (NJ.center C z) ω.1 (LD.normal (prof hc hz) ω) := by
  filter_upwards [sphere_touch h.pair.c h.pair.c0,centered_nu hc hz] with ω hp he
  rw [he] at hp
  unfold nu at hp
  rwa [dif_pos ⟨hc,hz⟩] at hp

def traceCost (n : ℕ) (r R D M : ℝ) :=
  mulGap (2/r) R (r/2)*coeff n (r/2)*D+(2/r)^2*M

theorem square_trial [Nontrivial (Space n)] {R' : ℝ}
    (h : Transport A C X Y) (ht : Tight B C G Y) (hm : C=mid A B)
    (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hr : 0<r) (hh : Padded A B C z w r R')
    (hδ : 0<δ) (hd : volume.real C-1 ≤ D*δ^2)
    (he : (∫ ω, ‖trace (scaled X w δ) C z ω‖^2 ∂σ n) ≤ M) :
    ∃ f : Dir n → ℝ, Integrable f (σ n) ∧
      (∀ᵐ ω ∂σ n, (supVal (blend A C z w) (nu (NJ.center C z) 0 ω)-1)^2 ≤ f ω) ∧
      (∫ ω, f ω ∂σ n) ≤ traceCost n r R D M*δ^2 := by
  have hz := hh.inside
  have hm' : ∀ᵐ ω ∂σ n, 2*(r/2) ≤ radius C z ω := by
    filter_upwards with ω
    rw [show 2*(r/2)=r by ring]
    exact sphere_lower hh.pair.c hh.pair.c0 hr hh.inC ω
  have hp := hh.nu_touch h.c hz
  have hp' := hp.mono fun _ hω => contact_norm hh.pair.c hr hh.inC hω
  obtain ⟨hi,hb⟩ := miss_bound h ht hm hR hc (show 0<2/r by positivity)
    (half_pos hr) hz hm' hp' hδ hd w
  let V := trace (scaled X w δ) C z
  have hv : Integrable (fun ω => ‖V ω‖^2) (σ n) :=
    ((trace_c (h.scaled_lip w δ).continuous h.c hz).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let f := fun ω => δ*miss A C z w δ X (prof h.c hz) ω + (δ*(2/r))^2*‖V ω‖^2
  refine ⟨f,(hi.const_mul _).add (hv.const_mul _),?_,?_⟩
  · filter_upwards [hp,hp',centered_nu h.c hz] with ω htouch hnorm hn
    rw [hn]
    unfold nu
    rw [dif_pos ⟨h.c,hz⟩]
    exact square_support h.a h.c hh htouch hδ hnorm (V ω)
  unfold f traceCost
  rw [integral_add (hi.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul]
  change (∫ ω, ‖V ω‖^2 ∂σ n) ≤ M at he
  linarith only [mul_le_mul_of_nonneg_left hb hδ.le,
    mul_le_mul_of_nonneg_left he (sq_nonneg (δ*(2/r)))]

end Planar.OP
