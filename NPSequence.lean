import NPError
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
    {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n}

/-- We normalize a supporting functional to take value one on the
boundary after translation by z. Off the domain of this chart it is zero. -/
def nu (C : Set (Space n)) (z : Space n) (ω : Dir n) : Dual n :=
  if h : PR.Solid C ∧ z∈interior C then LD.normal (prof h.1 h.2) ω else 0

def supportError (A C K : Set (Space n)) (w z : Space n) (δ : ℝ) (W : Edge n)
    (ω : Dir n) :=
  |change A C w δ (nu C z ω) - nu K z ω (W ω)|

/-- Identification of the actual support difference at moving normals.
All normalizations, translations and directions use the same chart. -/
theorem support_trace [Nontrivial (Space n)]
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, ∃ G, Tight (B j) (C j) G (Y j))
    (hmix : ∀ j, C j=JS.mix (A j) (B j) (1/2))
    (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    {P : ℕ → ℝ≥0} {D' : ℝ}
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hz : z∈interior K) :
    ∃ W : Edge n, IsTrace K z V W ∧
      Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Integrable (supportError (A j) (C j) K (w j) z (δ j) W) (σ n)) ∧
      Tendsto (fun j => ∫ ω, supportError (A j) (C j) K (w j) z (δ j) W ω ∂σ n)
        atTop (𝓝 0) := by
  obtain ⟨W,hW,hw⟩ := hF.strong hz
  let J := prof hF.body hz
  let H := fun j => if hj : z∈interior (C j) then prof (h j).c hj else J
  have hh : LD.closeTo J H := by
    refine hF.hd.congr' ?_
    filter_upwards [hF.center hz] with j hj
    unfold H
    rw [dif_pos hj]
    change hausdorffDist K (C j) = hausdorffDist (center K z) (center (C j) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  obtain ⟨M,hM,hb⟩ := LD.profile_bound J
  obtain ⟨m,hm,hr⟩ := radius_lower hF.body hz
  obtain ⟨hi,hu⟩ := conv_normal hh W
  have ht := trace_L1 (V:=fun j => trace (scaled (X j) (w j) (δ j)) (C j) z)
    (by
      filter_upwards [hF.center hz] with j hj
      exact (trace_c ((h j).scaled_lip _ _).continuous (h j).c hj).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hw
  let T := mulGap M R (m/2)*coeff n (m/2)*D
  have hu' := ((hd.const_mul T).add (ht.const_mul M)).add hu
  rw [mul_zero,mul_zero,add_zero,add_zero] at hu'
  let f := fun j => supportError (A j) (C j) K (w j) z (δ j) W
  have ha : ∀ᶠ j in atTop, Integrable (f j) (σ n) ∧
      (∫ ω, f j ω ∂σ n) ≤ T*δ j +
        M*(∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖ ∂σ n) +
        (∫ ω, err J (H j) W ω ∂σ n) := by
    filter_upwards [hF.center hz,hb H hh,hF.radii hz hm,hi] with j hj hp hr' hi'
    obtain ⟨G,hg'⟩ := hg j
    have hH : H j = prof (h j).c hj := dif_pos hj
    rw [hH] at hi' hp ⊢
    have heq : f j = deviation (A j) (C j) (w j) (δ j) (prof (h j).c hj) J W := by
      funext ω
      unfold f supportError nu
      rw [dif_pos (And.intro (h j).c hj),dif_pos (And.intro hF.body hz)]
      rfl
    rw [heq]
    refine deviation_le (h j) hg' (hmix j) hR (hc j) hM (half_pos hm) hj ?_ ?_
      (hδ j) (he j) (w j) J W hi'
    · filter_upwards [hr'] with ω hω
      linarith only [(abs_le.mp hω).1,hr ω]
    filter_upwards [hp,LD.normal_ae (prof (h j).c hj)] with ω hω hω'
    exact hω.2 _ hω'.1
  exact ⟨W,hW,hw,ha.mono (fun _ h => h.1),squeeze_zero'
    (Eventually.of_forall fun j => integral_nonneg (fun _ => abs_nonneg _))
    (ha.mono fun _ h => h.2) hu'⟩

end Planar.NP
