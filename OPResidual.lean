import OPTrace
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



def residue (A C : Set (Space n)) (z w : Space n) (δ : ℝ) (X : Space n → Space n)
    (ω : Dir n) :=
  |change A C w δ (nu C z ω) - nu C z ω (trace (scaled X w δ) C z ω)|

def residualCost (n : ℕ) (r R D : ℝ) :=
  2*(2/r)*(mulGap (2/r) R (r/2)*coeff n (r/2)*D)

/-- An interior net in the good transport set turns the first moment
of the normal error into a vanishing second moment. -/
theorem residual_estimate [Nontrivial (Space n)] {R' : ℝ}
    (h : Transport A C X Y) (ht : Tight B C G Y) (hm : C=mid A B)
    (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hr : 0<r) (hh : Padded A B C z w r R')
    (hδ : 0<δ) (hd : volume.real C-1 ≤ D*δ^2) (ht' : 0<t)
    (hv : ∀ x∈C, ∃ y∈G, dist x y≤t ∧ ‖disp X w y‖ ≤ t) :
    Integrable (fun ω => (residue A C z w δ X ω)^2) (σ n) ∧
    (∫ ω, (residue A C z w δ X ω)^2 ∂σ n) ≤ residualCost n r R D*t := by
  have hz := hh.inside
  have hm' : ∀ᵐ ω ∂σ n, 2*(r/2) ≤ radius C z ω := by
    filter_upwards with ω
    rw [show 2*(r/2)=r by ring]
    exact sphere_lower hh.pair.c hh.pair.c0 hr hh.inC ω
  have hp := hh.nu_touch h.c hz
  have hp' := hp.mono fun _ hω => contact_norm hh.pair.c hr hh.inC hω
  obtain ⟨hi,hb⟩ := miss_bound h ht hm hR hc (show 0<2/r by positivity)
    (half_pos hr) hz hm' hp' hδ hd w
  let f := miss A C z w δ X (prof h.c hz)
  have hfe : residue A C z w δ X=f := by
    funext ω
    simp only [residue,f,miss,nu,dif_pos (And.intro h.c hz)]
  rw [hfe]
  let M := δ⁻¹*(2*(2/r)*t)
  have hM : 0<M := by unfold M; positivity
  have hu : ∀ᵐ ω ∂σ n, f ω^2 ≤ M*f ω := by
    filter_upwards [hp',LD.normal_ae (prof h.c hz)] with ω hω hn
    have hs := contact_max h.c hz hn.1
    have hx := ray_mem h.c hz ω (radius C z ω) ⟨radius_pos h.c hz _,le_rfl⟩
    obtain ⟨y,hy,hy',_⟩ := hv _ hx
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (miss_eq h hs hx hδ w).le.trans ?_
    exact mul_le_mul_of_nonneg_left ((gap_le h ht hm hs hy).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hω (by norm_num)) hy' dist_nonneg
        (by positivity))) (inv_pos.mpr hδ).le
  have he : Integrable (fun ω => f ω^2) (σ n) := by
    refine (hi.const_mul M).mono' (hi.1.pow 2) ?_
    filter_upwards [hu] with ω hω
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨he,(integral_mono_ae he (hi.const_mul M) hu).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb hM.le).trans_eq ?_
  unfold M residualCost
  field_simp
  ring

end Planar.OP
