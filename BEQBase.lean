import BEPUniform
import ORDiagonal
import MDVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEQ
open Dimension ND NP NJ OP OQ
variable {n : ℕ} {K X Y : Set (Space (n+2))}
  {S T A B U : ℕ → Set (Space (n+2))}
  {s c v e E : ℝ} {p : Space (n+2)}
  {F : Dir (n+2) → ℝ} {ε δ : ℕ → ℝ}

/-- A fixed positive volume floor suffices for compactness. We need no
choice of an inball for the moving test bodies. -/
def Window (K Y : Set (Space (n+2))) : Prop :=
  PR.Solid Y ∧ Y ⊆ cthickening 1 K ∧ volume.real K/2 ≤ volume.real Y

theorem eventual (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (hh : Near K U) :
    ∀ᶠ j in atTop, Window K (U j) := by
  have hv := (hh.mass hk hu).eventually_const_lt (half_lt_self hk.pos)
  filter_upwards [hv,Tendsto.eventually_lt_const zero_lt_one hh] with j hj hd
  refine ⟨hu j,fun x hx => ?_,hj.le⟩
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hu j).nonempty
    hk.compact.isBounded (hu j).compact.isBounded
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hd hf
  exact mem_cthickening_of_dist_le _ _ _ _ hy (by rw [dist_comm]; exact hxy.le)

theorem compact (hk : PR.Solid K) (hu : ∀ j, Window K (U j)) :
    ∃ (q : ℕ → ℕ) (Y : Set (Space (n+2))), StrictMono q ∧ PR.Solid Y ∧ Near Y (U ∘ q) := by
  have hK := hk.compact.cthickening (r:=1)
  obtain ⟨q,Y,hq,hY,hY',_,ht⟩ := MD.select hK (fun j => (hu j).1)
    (fun j => (hu j).2.1)
  have hc (j) : PR.Solid ((U ∘ q) j) := (hu (q j)).1
  have hv := MD.volume_limit hY hY' hc ht hK (fun j => (hu (q j)).2.1)
  have hm : volume.real K/2 ≤ volume.real Y :=
    ge_of_tendsto hv (Eventually.of_forall fun j => (hu (q j)).2.2)
  exact ⟨q,Y,hq,⟨hY,MD.convex_limit hY hY' hc ht,(half_pos hk.pos).trans_le hm⟩,ht⟩

def change (S T Y : Set (Space (n+2))) :=
  Real.sqrt (Q T T Y) - Real.sqrt (Q S S Y)

/-- Uniform continuity of the square root energy under replacement of
the base, including at zero energy, without a lower bound on Q. -/
theorem uniform (hk : PR.Solid K) (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hS : Near K S) (hT : Near K T) (he : 0<e) :
    ∀ᶠ j in atTop, ∀ Y, Window K Y → |change (S j) (T j) Y| < e := by
  by_contra h
  obtain ⟨r,hr,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hh
  choose U hu hf using hh
  obtain ⟨q,Y,hq,hY,hU⟩ := compact hk hu
  have hq' := (hr.comp hq).tendsto_atTop
  have hs' (j) : PR.Solid ((S ∘ (r ∘ q)) j) := hs _
  have ht' (j) : PR.Solid ((T ∘ (r ∘ q)) j) := ht _
  have hu' (j) : PR.Solid ((U ∘ q) j) := (hu _).1
  unfold Near at hS hT
  have h₁ := continuous_Q hk hk hY ht' ht' hu' (hT.comp hq') (hT.comp hq') hU
  have h₂ := continuous_Q hk hk hY hs' hs' hu' (hS.comp hq') (hS.comp hq') hU
  have hl := (h₁.sqrt.sub h₂.sqrt).abs
  rw [sub_self,abs_zero] at hl
  obtain ⟨j,hj⟩ := (hl.eventually_lt_const he).exists
  exact not_lt.mpr (hf (q j)) hj

end Planar.BEQ
