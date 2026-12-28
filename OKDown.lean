import OKShapeV
import OKFiber


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

open LB.Patch
variable {K J : Set E}

/-- Move vertical sections down so that they all start at height zero. -/
def down (K : Set E) : Set E := {z | ∃ a∈K, ∃ b∈K,
    a 0=z 0 ∧ b 0=z 0 ∧ 0≤z 1 ∧ z 1=b 1-a 1}

theorem down_compact (h : IsCompact K) : IsCompact (down K) := by
  let A := (K ×ˢ K) ∩ {p : E×E | p.1 0 = p.2 0 ∧ p.1 1≤p.2 1}
  have ha : IsCompact A := by
    refine (h.prod h).inter_right ?_
    rw [setOf_and]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have he : down K = (fun p : E×E => point (p.1 0) (p.2 1-p.1 1)) '' A := by
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,hx,hy,hz,he⟩
      refine ⟨(a,b),⟨⟨ha,hb⟩,hx.trans hy.symm,sub_nonneg.mp (he ▸ hz)⟩,?_⟩
      ext i
      fin_cases i
      · exact hx
      exact he.symm
    rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hx,hy⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl,hx.symm,sub_nonneg.mpr hy,rfl⟩
  rw [he]
  exact ha.image (by fun_prop)

theorem down_convex (h : Convex ℝ K) : Convex ℝ (down K) := by
  rintro z ⟨a,ha,b,hb,h₁,h₂,h₃,h₄⟩ w ⟨c,hc,d,hd,k₁,k₂,k₃,k₄⟩ α β hα hβ he
  refine ⟨_,h ha hc hα hβ he,_,h hb hd hα hβ he,?_⟩
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h₁,h₂,k₁,k₂,true_and]
  exact ⟨add_nonneg (mul_nonneg hα h₃) (mul_nonneg hβ k₃),by rw [h₄,k₄];ring⟩

theorem same_fst {a b z : E} (h : Convex ℝ K) (ha : a∈K) (hb : b∈K)
    (hx : a 0=z 0) (hy : b 0=z 0) (hz : z 1∈Icc (a 1) (b 1)) : z∈K := by
  have hp : Convex ℝ {r : ℝ | point (z 0) r∈K} := by
    intro x h₁ y h₂ α β hα hβ he
    have hu : point (z 0) (α • x+β • y) = α • point (z 0) x+β • point (z 0) y := by
      ext i
      fin_cases i
      · simp;rw [← add_mul,he,one_mul]
      rfl
    exact (show point (z 0) (α • x+β • y)∈K by rw [hu];exact h h₁ h₂ hα hβ he)
  have pt (x : E) : point (x 0) (x 1)=x := by ext i;fin_cases i <;> rfl
  have e₁ : point (z 0) (a 1)∈K := by rw [← hx,pt];exact ha
  have e₂ : point (z 0) (b 1)∈K := by rw [← hy,pt];exact hb
  have e : point (z 0) (z 1)∈K := hp.ordConnected.out e₁ e₂ hz
  rwa [pt] at e

theorem down_vol (hc : IsCompact K) (h : Convex ℝ K) :
    volume.real (down K)=volume.real K := by
  symm
  refine Fiber.vol ?_ hc (down_compact hc)
  intro x
  let A := K ∩ {a : E | a 0=x}
  have hA : IsCompact A := hc.inter_right (isClosed_eq (LB.proj 0) continuous_const)
  by_cases hn : A.Nonempty
  · obtain ⟨p,⟨hp,hx⟩,hmin⟩ := hA.exists_isMinOn hn (LB.proj 1).continuousOn
    change p 0=x at hx
    refine ⟨-(p 1),fun z w hz hw hy => ?_⟩
    constructor
    · intro hzk
      have hh : p 1 ≤ z 1 := hmin (show z∈A from ⟨hzk,hz⟩)
      exact ⟨p,hp,z,hzk,hx.trans hw.symm,hz.trans hw.symm,by linarith only [hy,hh],
        by linarith only [hy]⟩
    rintro ⟨a,ha,b,hb,h₁,h₂,h₃,h₄⟩
    have hl : p 1≤a 1 := hmin (show a∈A from ⟨ha,h₁.trans hw⟩)
    exact same_fst h hp hb (hx.trans hz.symm) (h₂.trans (hw.trans hz.symm))
      ⟨by linarith only [h₃,hy],by linarith only [hl,h₄,hy]⟩
  refine ⟨0,fun z w hz hw _ => ?_⟩
  constructor
  · exact fun h => (hn ⟨z,h,hz⟩).elim
  rintro ⟨a,ha,b,hb,h₁,_⟩
  exact (hn ⟨a,ha,h₁.trans hw⟩).elim

theorem down_solid (hk : Solid K) : Solid (down K) :=
  ⟨down_compact hk.compact,down_convex hk.convex,(down_vol hk.compact hk.convex).symm ▸ hk.pos⟩

theorem down_zero (h : 0∈K) : 0∈down K :=
  ⟨0,h,0,h,rfl,rfl,le_rfl,by simp⟩

end Planar.OK
