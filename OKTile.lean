import OKReflect


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}


def tile (u γ : ℝ) (v : E) (t : ℝ) := LP.move (t • v) (LB.slice u γ t)

theorem mem_tile : x∈tile u γ v t ↔
    0≤x 0+t*v 0 ∧ x 0+t*v 0≤t ∧ 0≤x 1+t*v 1 ∧
    x 1+t*v 1 ≤ t+γ+(u-1)*(x 0+t*v 0) := by
  rw [tile,moved_iff]
  simp only [LB.slice,mem_setOf_eq,mem_Icc,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,and_assoc]

theorem tile_mono (h : v∈LB.slice u 0 1) (hab : a≤b) :
    tile u γ v a ⊆ tile u γ v b := by
  intro x hx
  rw [mem_tile] at hx ⊢
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  have hd := sub_nonneg.mpr hab
  exact ⟨by linarith only [h₁,mul_nonneg hd h.1.1],
    by linarith only [h₂,mul_le_mul_of_nonneg_left h.1.2 hd],
    by linarith only [h₃,mul_nonneg hd h.2.1],
    by linarith only [h₄,mul_le_mul_of_nonneg_left h.2.2 hd]⟩

theorem tile_compact (u γ : ℝ) (v : E) (t : ℝ) : IsCompact (tile u γ v t) :=
  (LB.compact ..).image (continuous_id.sub continuous_const)

theorem tile_mix {α β z w : ℝ} {p q : E} (ha : 0≤α) (hb : 0≤β) (he : α+β=1)
    (hp : p∈tile u γ v z) (hq : q∈tile u γ v w) :
    α • p+β • q ∈ tile u γ v (α*z+β*w) := by
  rcases hp with ⟨p,hp,rfl⟩
  rcases hq with ⟨q,hq,rfl⟩
  refine ⟨_,LB.mix ha hb he hp hq,?_⟩
  simp only [smul_sub,add_smul,mul_smul]
  abel

def times (u γ : ℝ) (v x : E) := {t : ℝ | 0≤t ∧ x∈tile u γ v t}
def htV (u γ : ℝ) (v x : E) := sInf (times u γ v x)

theorem htV_nn (u γ : ℝ) (v x : E) : 0≤htV u γ v x := by
  rcases (times u γ v x).eq_empty_or_nonempty with h|h
  · simp [htV,h]
  exact le_csInf h fun _ h => h.1

theorem htV_iff (h : v∈LB.slice u 0 1) (ht : 0≤t) :
    (times u γ v x).Nonempty ∧ htV u γ v x≤t ↔ x∈tile u γ v t := by
  have hb : BddBelow (times u γ v x) := ⟨0,fun _ h => h.1⟩
  constructor
  · rintro ⟨hn,hl⟩
    have hc : IsClosed (times u γ v x) := by
      simp only [times,mem_tile,setOf_and]
      repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
    exact tile_mono h hl (hc.csInf_mem hn hb).2
  exact fun hx => ⟨⟨t,ht,hx⟩,csInf_le hb ⟨ht,hx⟩⟩

end Planar.OK
