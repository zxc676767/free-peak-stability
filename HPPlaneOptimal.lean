import HPPlaneBound
import FGQuantileMax

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Form V} {H : V → Ω → ℝ} {α : Ω → ℝ}

open FG

/-- Both branches, including the zero endpoints. At equality both
branch conditions apply when their values coincide. -/
def Criteria (A : Form V) (K P U : V) (H : V → Ω → ℝ)
    (μ : Measure Ω) (α : Ω → ℝ) (c f g h : ℝ) :=
  -A.B U U=1 ∧
  ((f^2 ≤ g*h → A.B P P=0) ∧
   (g*h ≤ f^2 → Surface.residual H K P α c f g h =ᵐ[μ] 0)) ∧
  A.Radical ((P-f • K)-bound f g h • U)

theorem Surface.all_bound (S : Surface A K P H μ α c f g h)
    (hu : A.B U K = 0) (he : -A.B U U ≤ 1)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (∫ ω, H U ω * α ω ∂μ) ≤ 2*bound f g h := by
  have ht : 0 ≤ bound f g h := le_min hf (Real.sqrt_nonneg _)
  rcases ht.eq_or_lt with hz|hz
  · have hm := S.spread_bound hf hg hh
    rw [← hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hm
    have hx := A.tangent S.unit S.tangent_P
    have hr := (A.null_iff S.unit S.tangent_P).mp (by linarith only [hx,hm])
    rw [S.score hu,A.symm U _,hr U,← hz]
    simp
  have hs := lt_min_iff.mp hz
  have hp := Real.sqrt_pos.mp hs.2
  have hg' : 0 < g := lt_of_le_of_ne hg (fun h' => by rw [← h',mul_zero] at hp;exact lt_irrefl _ hp)
  have hh' : 0 < h := lt_of_le_of_ne hh (fun h' => by rw [← h',zero_mul] at hp;exact lt_irrefl _ hp)
  exact (S.sharp hu he hs.1 hg' hh').1

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
  {ν : Measure I} {ν' : Measure J} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {X : I → ℝ} {Y' : J → ℝ} {E : ℝ → Set I} {D : ℝ → Set J} {F L : ℝ → ℝ}

theorem quantile_pos (hf : QuantileData ν X E F) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < F c := by
  have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hr : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have ha : 0 < (1-c)/2 := by linarith only [hc.2]
  have hb : 0 < (1+c)/2 := by linarith only [hc.1]
  have hd := hf.strict.2 hl hr (by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hd
  rw [show (1-c)/2*(-1)+(1+c)/2*1=c by ring] at hd
  exact lt_of_le_of_lt (add_nonneg (mul_nonneg ha.le (hf.bounds _ hl).1)
    (mul_nonneg hb.le (hf.bounds _ hr).1)) hd

/-- Sharp mixed-area estimate with simultaneous tests for all equality
conditions at the unique scalar optimum. -/
theorem optimized (hf : QuantileData ν X E F) (hl : QuantileData ν' Y' D L) :
    ∃ c₀ : ℝ, (c₀ ∈ Ioo (-1:ℝ) 1 ∧ 0 < objective F L c₀ ∧
      IsMaxOn (objective F L) (Icc (-1:ℝ) 1) c₀) ∧
    ∀ (K P U : V) (c : ℝ) (α : Ω → ℝ), c ∈ Icc (-1:ℝ) 1 →
      Surface A K P H μ α c (F c) (L (-c)) (F (-c)) →
      A.B U K = 0 → -A.B U U ≤ 1 →
        (∫ ω, H U ω * α ω ∂μ) ≤ 2*objective F L c₀ ∧
        ((∫ ω, H U ω * α ω ∂μ) = 2*objective F L c₀ ↔
          c=c₀ ∧ Criteria A K P U H μ α c (F c) (L (-c)) (F (-c))) := by
  obtain ⟨c₀,h₀,hw⟩ := quantile_maximizer hf hl
  refine ⟨c₀,h₀,?_⟩
  intro K P U c α hc S hu he
  have hm : (∫ ω, H U ω * α ω ∂μ) ≤ 2*objective F L c :=
    S.all_bound hu he (hf.bounds _ hc).1 (hl.bounds _ (neg_mem hc)).1 (hf.bounds _ (neg_mem hc)).1
  have hh : objective F L c ≤ objective F L c₀ := h₀.2.2 hc
  refine ⟨hm.trans (mul_le_mul_of_nonneg_left hh (by norm_num)),?_⟩
  have hc₀ := h₀.1
  have hc' : -c₀ ∈ Ioo (-1:ℝ) 1 :=
    ⟨neg_lt_neg hc₀.2,by linarith only [hc₀.1]⟩
  have hr : (∫ ω, H U ω * α ω ∂μ) = 2*objective F L c₀ →
      c=c₀ := by
    intro h
    have eq : objective F L c = objective F L c₀ := by linarith only [hh,hm,h]
    have hp : 0 < objective F L c := eq.symm ▸ h₀.2.1
    have hi : c ∈ Ioo (-1:ℝ) 1 := by
      have hf' : F 1 = 0 := by
        rw [hf.formula _ (by norm_num),hf.upper];norm_num
      constructor
      · exact lt_of_le_of_ne hc.1 fun h => by rw [← h,objective] at hp;simp [hf'] at hp
      exact lt_of_le_of_ne hc.2 fun h => by rw [h,objective] at hp;simp [hf'] at hp
    exact hw _ ⟨hi,hp,fun x hx => (h₀.2.2 hx).trans_eq eq.symm⟩
  constructor
  · intro h
    refine ⟨hr h,?_⟩
    have hcc := hr h
    subst c
    exact (S.sharp hu he (quantile_pos hf hc₀) (quantile_pos hl hc') (quantile_pos hf hc')).2.mp h
  rintro ⟨rfl,h⟩
  exact (S.sharp hu he (quantile_pos hf hc₀) (quantile_pos hl hc') (quantile_pos hf hc')).2.mpr h

end Planar.HP
