import OPMove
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
variable {G : ℕ → Set (Space n)}



theorem actual_chords [Nontrivial (Space n)] (hn : 0<n) {u : ℝ}
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hb : ∀ j, PR.Solid (B j)) (hv : ∀ j, volume.real (B j)=1)
    (hr : 0<r) (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j)
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hp : ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖))
    (hu : 0<u)
    (hc' : ∀ᶠ j in atTop,
      Pair (move (B j) (-w j) z) (move (A j) (w j) z) (NJ.center (C j) z) ∧
      closedBall 0 u ⊆ move (B j) (-w j) z ∧ closedBall 0 u ⊆ move (A j) (w j) z ∧
      closedBall 0 u ⊆ NJ.center (C j) z)
    (hw : Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0)) :
    ∃ T>0, ∀ᶠ j in atTop, (∫ ω : Dir n, loss (move (B j) (-w j) z)
      (move (A j) (w j) z) (NJ.center (C j) z) ω.1 ∂σ n) ≤ T*(δ j)^2 := by
  have hi : ∀ᶠ j in atTop, MemLp (trace (scaled (X j) (w j) (δ j)) (C j) z) 2 (σ n) := by
    filter_upwards [hp] with j hj
    exact (trace_c ((h j).scaled_lip _ _).continuous (h j).c hj.inside).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM,hT⟩ := square_bd
    (F:=fun j => trace (scaled (X j) (w j) (δ j)) (C j) z) hw hi (Lp.memLp W)
  let L := ((2*n*D+(R+‖z‖)^n*(2*penalty n)*(4*traceCost n r R D M))/u^n)
  refine ⟨|L|+1,by positivity,?_⟩
  filter_upwards [hp,hT,hc'] with j hj hx hj'
  obtain ⟨f,hf,hb',ht⟩ := square_trial (h j) (hg j) (hm j) hR (hc j) hr hj (hδ j) (he j) hx
  have hd : volume.real (NJ.center (C j) z)-1 ≤ D*(δ j)^2 := by
    rw [center_vol];exact he j
  have hh : ∀ᵐ ω ∂σ n,
      (supVal (move (B j) (-w j) z) (nu (NJ.center (C j) z) 0 ω)-1)^2 ≤ 4*f ω := by
    filter_upwards [hb',sphere_touch hj.pair.c hj.pair.c0] with ω hω ht'
    rw [move_square (h j).a (hb j) (h j).c (hm j) hj ht']
    exact mul_le_mul_of_nonneg_left hω (by norm_num)
  have ht' : (∫ ω, 4*f ω ∂σ n) ≤ (4*traceCost n r R D M)*(δ j)^2 := by
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  refine le_trans (b:=L*(δ j)^2) ?_
    (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self L]) (sq_nonneg _))
  exact loss_global hn hj'.1 hu hj'.2.1 hj'.2.2.1 hj'.2.2.2 (by positivity)
    hj.outC (move_unit (hv j) _ _).ge (move_unit (h j).unit _ _).ge hd (hf.const_mul _) hh ht'

end Planar.OP
