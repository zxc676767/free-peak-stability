import OPChords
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


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
  {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n} {W : Edge n}
  {P : ℕ → ℝ≥0} {D' : ℝ}

def quadraticCost (n : ℕ) (r R D M T : ℝ) :=
  ((2*n*D+T^n*(2*penalty n)*(traceCost n r R D M))/r^n)

theorem chord_estimate [Nontrivial (Space n)] (hn : 0<n)
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, ∃ G, Tight (B j) (C j) G (Y j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hr : 0<r) (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j)
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hp : ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖))
    (hw : Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0)) :
    ∃ T>0, ∀ᶠ j in atTop, chords (A j) (B j) (C j) z (w j) ≤ T*(δ j)^2 := by
  have hi : ∀ᶠ j in atTop, MemLp (trace (scaled (X j) (w j) (δ j)) (C j) z) 2 (σ n) := by
    filter_upwards [hp] with j hj
    exact (trace_c ((h j).scaled_lip _ _).continuous (h j).c hj.inside).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM,hT⟩ := square_bd
    (F:=fun j => trace (scaled (X j) (w j) (δ j)) (C j) z) hw hi (Lp.memLp W)
  let L := quadraticCost n r R D M (R+‖z‖)
  refine ⟨|L|+1,by positivity,?_⟩
  filter_upwards [hp,hT] with j hj hx
  obtain ⟨G,hg'⟩ := hg j
  obtain ⟨f,hf,hb,ht⟩ := square_trial (h j) hg' (hm j) hR (hc j) hr hj (hδ j) (he j) hx
  have hd : volume.real (NJ.center (C j) z)-1 ≤ D*(δ j)^2 := by
    rw [center_vol];exact he j
  have hh : chords (A j) (B j) (C j) z (w j) ≤ L*(δ j)^2 :=
    loss_global hn hj.pair hr hj.inA hj.inB hj.inC (by positivity)
      hj.outC hj.unitA hj.unitB hd hf hb ht
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self L]) (sq_nonneg _))

end Planar.OP
