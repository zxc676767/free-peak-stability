import LXEquality
import LXObserved
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

open LB
attribute [local instance] LB.unit_prob
variable {U W : ℝ → ℝ}

def Peak (U W : ℝ → ℝ) (a : ℝ) :=
  a ∈ Ioo (-1:ℝ) 1 ∧ 0 < FG.objective U W a ∧
    IsMaxOn (FG.objective U W) (Icc (-1:ℝ) 1) a

structure Test (K P J : Set (Space 2)) (U W : ℝ → ℝ) (c : ℝ) : Prop where
  inside : c∈Ioo (-1:ℝ) 1
  left : Body P
  right : Body J
  mass : mixed K P=U c
  split : P+J=(U c+W (-c)) • K
  cost : mixed J P≤(U c+U (-c))*mixed J K

theorem Test.control (ht : Test K P J U W c) (hs : 0<1+2*s) (hu : QData s U W)
    (hk : Body K) (hv : volume.real K=1) :
    Part K P ∧ length K P ≤ FG.objective U W c ∧
    U c^2 - FG.objective U W c ^2 = max 0 (U c^2-W (-c)*U (-c)) := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hu
  have he : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg ht.inside.2,by linarith only [ht.inside.1]⟩
  have hp := (HP.quantile_pos hf ht.inside).le
  have hg := (HP.quantile_pos hl he).le
  have hq := add_nonneg hp hg
  unfold FG.objective
  rw [mul_comm (U (-c)) (W (-c))]
  exact ⟨⟨ht.left,J,_,ht.right,hq,ht.split⟩,
    sharp_length hk ht.left ht.right hv ht.mass hq ht.split ht.cost,
    minimum_square hp hg (HP.quantile_pos hf he).le⟩

end Planar.LX
