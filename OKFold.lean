import OKPlaced


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

def fold (u γ e d ρ : ℝ) := LB.slice u (γ*d) 1 ∩
  {x : E | ρ*(γ*e*(1+γ*d+(u-1)*x 0)-x 0) ≤ γ*e*x 1 ∧
    γ*e*x 1 ≤ x 0 + ρ*(γ*e*(1+γ*d+(u-1)*x 0)-x 0)}

theorem fold_comp (u γ e d ρ : ℝ) : IsCompact (fold u γ e d ρ) := by
  apply (LB.compact u (γ*d) 1).inter_right
  rw [setOf_and]
  have h := LB.proj 0
  have h' := LB.proj 1
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem fold_conv (u γ e d ρ : ℝ) : Convex ℝ (fold u γ e d ρ) := by
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,h₄⟩ α β ha hb he'
  have hxy := LB.mix ha hb he' hx hy
  rw [← add_mul,he',one_mul] at hxy
  refine ⟨hxy,?_⟩
  simp only [mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hz := congrArg (· * (ρ*(γ*e*(1+γ*d)))) he'
  dsimp only at hz
  ring_nf at hz
  exact ⟨by linarith only [hz,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₃ hb],
    by linarith only [hz,mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left h₄ hb]⟩

theorem fold_vertex (hg : 0≤γ) {e : ℝ} (hd : 0≤d) (hv : v∈LB.slice u 0 1) :
    ∃ ρ∈Icc (0:ℝ) 1, v∈fold u γ e d ρ := by
  let H := 1+γ*d+(u-1)*v 0
  have hy : v 1≤H := by unfold H;linarith only [hv.2.2,mul_nonneg hg hd]
  have ht : ∃ ρ∈Icc (0:ℝ) 1, ρ*H=v 1 := by
    rcases (hv.2.1.trans hy).eq_or_lt with h|h
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith only [h,hy,hv.2.1]⟩
    exact ⟨_,⟨div_nonneg hv.2.1 h.le,(div_le_one h).mpr hy⟩,div_mul_cancel₀ _ h.ne'⟩
  obtain ⟨ρ,⟨ha,hb⟩,hz⟩ := ht
  refine ⟨ρ,⟨ha,hb⟩,⟨hv.1,hv.2.1,hy⟩,?_⟩
  unfold H at hz
  simp only [mem_setOf_eq]
  constructor <;> linarith only [congrArg (γ*e*·) hz,mul_nonneg ha hv.1.1,mul_le_mul_of_nonneg_right hb hv.1.1]

def Fiber (A B : Set E) : Prop := ∀ x : ℝ, ∃ c : ℝ, ∀ z w : E,
  z 0=x → w 0=x → w 1=z 1+c → (z∈A ↔ w∈B)

theorem Fiber.vol {A B : Set E} (h : Fiber A B) (ha : IsCompact A) (hb : IsCompact B) :
    volume.real A = volume.real B := by
  have h₁ := (split_mp.symm splitE).measure_preimage ha.measurableSet.nullMeasurableSet
  have h₂ := (split_mp.symm splitE).measure_preimage hb.measurableSet.nullMeasurableSet
  have hl (x y : ℝ) : (splitE.symm (x,y)) 0 = x ∧ (splitE.symm (x,y)) 1=y := by
    have hh := splitE.apply_symm_apply (x,y)
    rw [split_apply,Prod.mk.injEq] at hh
    exact hh
  rw [Measure.real,Measure.real,← h₁,← h₂]
  congr 1
  rw [Measure.volume_eq_prod,Measure.prod_apply (ha.measurableSet.preimage splitE.symm.measurable),
    Measure.prod_apply (hb.measurableSet.preimage splitE.symm.measurable)]
  apply lintegral_congr
  intro x
  obtain ⟨c,hc⟩ := h x
  have hset : Prod.mk x ⁻¹' (splitE.symm ⁻¹' A) =
      (fun y => y+c) ⁻¹' (Prod.mk x ⁻¹' (splitE.symm ⁻¹' B)) := by
    ext y
    exact hc _ _ (hl x y).1 (hl x (y+c)).1 (by rw [(hl x y).2,(hl x (y+c)).2])
  rw [hset,measure_preimage_add_right]


end Planar.OK
