import BBZShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

variable {Z : ℕ → Space n} {k : ℕ → ℝ} {B : ℝ}

/-- The source body is fixed. Its origin need only belong to the body. -/
theorem compact (hn : 0<n) (hk : PR.Solid K) (hz : 0∈K)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hκ : ∀ j, 0<k j)
    (hB : ∀ᶠ j in atTop, delta K (shell K (Z j) (k j))/d j ≤ B) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun j => (k (p j)-1)/d (p j)) atTop (𝓝 β) ∧
      Tendsto (fun j => (d (p j))⁻¹ • Z (p j)) atTop (𝓝 x) := by
  obtain ⟨L,hL⟩ := hk.compact.isBounded.subset_closedBall 0
  let V := volume.real K
  have hv : 0<V := hk.pos
  let R := |L|+1
  have hR : 0<R := by unfold R; positivity
  have ho : K ⊆ closedBall 0 R :=
    hL.trans (closedBall_subset_closedBall ((le_abs_self L).trans (lt_add_one _).le))
  let f := fun j => ((k j-1)/d j,(d j)⁻¹ • Z j)
  let D := closedBall (0:ℝ) (B/V) ×ˢ closedBall (0:Space n) (8*R*B/V)
  have hc : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have ht := hd'.const_mul B
  rw [mul_zero] at ht
  have he : ∀ᶠ j in atTop, f j ∈ D := by
    filter_upwards [hB,ht.eventually_lt_const (show 0<V/4 by positivity)] with j hb he
    have hu := QD.bounds hn hk hz hv le_rfl hR ho (hκ j) (hd j) hb he.le
    simpa only [D,f,mem_prod,mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hu
  obtain ⟨⟨β,x⟩,_,p,hp,hlim⟩ := hc.tendsto_subseq' he.frequently
  exact ⟨p,β,x,hp,(continuous_fst.tendsto _).comp hlim,(continuous_snd.tendsto _).comp hlim⟩

end Planar.BBZ


