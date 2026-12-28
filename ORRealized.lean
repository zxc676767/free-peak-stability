import ORMatched
import ORDeficit
import ORAttain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

def halfway (S T : ℕ → Set (Space n)) := fun j => ON.segment (S j) (T j) (1/2)

theorem prepare (hx : PR.Solid X) (hz : 0∈interior X) (hu : volume.real X=1)
    (hf : MemLp f 2 (σ (m+2))) (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hs' : ∀ j, volume.real (S j)=1) (ht' : ∀ j, volume.real (T j)=1)
    (hS : Near X S) (hT : Near X T)
    (hl : Tendsto (fun j => error 2 (halfway S T j) (S j) (T j) 0 (δ j) f) atTop (𝓝 0))
    (hv : Tendsto (fun j => ON.excess (S j) (T j) (δ j) (1/2)) atTop (𝓝 E)) :
    Aligned X S T (halfway S T) (fun j => δ j/2) f := by
  let C := halfway S T
  have hi : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hc (j) : PR.Solid (C j) := stable (hs j) (ht j) hi
  have hC : Near X C := hS.same hT hx hs ht hi
  have hp : ∀ᶠ j in atTop, Pair (S j) (T j) (C j) := by
    filter_upwards [centers hx hz hs hS,centers hx hz ht hT,centers hx hz hc hC] with j hj hj' hj''
    exact ⟨hs j,ht j,hc j,hj,hj',hj'',(mid_segment _ _).symm⟩
  obtain ⟨D,hD⟩ := hv.bddAbove_range
  let d := 4*(|D|+1)
  have hd' : 0<d := by unfold d;positivity
  have hd'' (j) : volume.real (C j)-1≤d*(δ j/2)^2 := by
    have hh : ON.excess (S j) (T j) (δ j) (1/2) ≤ D := hD (mem_range_self j)
    rw [ON.excess,div_le_iff₀ (sq_pos_of_pos (hd j))] at hh
    refine hh.trans ?_
    unfold d
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg (δ j)),sq_nonneg (δ j)]
  refine ⟨hx,hz,hu,hs,ht,hs',ht',fun j => half_pos (hd j),?_,
    fun _ => (mid_segment _ _).symm,hS,hT,hC,hp,⟨d,hd',hd''⟩,?_,hf,?_⟩
  · simpa only [zero_div] using h₀.div_const 2
  · obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
    obtain ⟨B,hB⟩ := hx.compact.exists_bound_of_continuousOn continuous_id.continuousOn
    let R := |B|+1
    have hR : 0<R := by unfold R; positivity
    let n := m+2
    let c := (2*(n:ℝ)*d+R^n*(2*penalty n)*(2*(1+∫ ω, f ω^2 ∂σ n)))/r^n
    refine ⟨|c|+1,by positivity,?_⟩
    have h₁ := MD.inside hx.compact hx.nonempty hs hS (isCompact_closedBall _ _) hr'
    have h₂ := MD.inside hx.compact hx.nonempty ht hT (isCompact_closedBall _ _) hr'
    have h₃ := MD.inside hx.compact hx.nonempty hc hC (isCompact_closedBall _ _) hr'
    filter_upwards [h₁,h₂,h₃,hp,hl.eventually_lt_const zero_lt_one,
      Tendsto.eventually_lt_const zero_lt_one hC] with j ha hb hj h hℓ hdist
    have ho : C j ⊆ closedBall 0 R := by
      intro y hy
      have hw := hausdorffEdist_ne_top_of_nonempty_of_bounded hx.nonempty (hc j).nonempty
        hx.compact.isBounded (hc j).compact.isBounded
      obtain ⟨x,hx',hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hdist hw
      rw [mem_closedBall]
      have hq := dist_triangle y x 0
      rw [dist_zero_right x,dist_comm y x] at hq
      exact hq.trans ((add_le_add hxy.le ((hB x hx').trans (le_abs_self _))).trans_eq (add_comm ..))
    exact (radial_bill (by omega : 0<m+2) h hr (ha.trans interior_subset)
      (hb.trans interior_subset) (hj.trans interior_subset) hR ho (hs' j) (ht' j)
      (hd'' j) (hd j) (good_two hf) hℓ.le).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using hl

end Planar.OR
