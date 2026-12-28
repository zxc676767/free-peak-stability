import KGProfile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

/-- Graph projected horizontally and measured along a signed vertical
coordinate. The bounds may be nonoptimal. -/
structure Face (A : Set E) (Y : E →ₗ[ℝ] ℝ) where
  l : ℝ
  r : ℝ
  F : ℝ → ℝ
  meas : Measurable F
  convex : Convex ℝ A
  compact : IsCompact A
  nonempty : A.Nonempty
  support : ∀ w ∈ A, w.1 ∈ Icc l r
  bound : ∀ w ∈ A, Y w ≤ F w.1
  att : ∀ x ∈ Icc l r, ∃ w∈A, w.1=x ∧ Y w=F x

def Exposed (A : Set E) (Y : E →ₗ[ℝ] ℝ) (X : ℝ → E) : Prop :=
  ∀ p, X p ∈ A ∧ ∀ w ∈ A, Y w-p*w.1 ≤ Y (X p)-p*(X p).1

theorem exposed_exists (h : IsCompact A) (h₀ : A.Nonempty)
    (Y : E →ₗ[ℝ] ℝ) : ∃ X, Exposed A Y X := by
  have he (p : ℝ) := h.exists_isMaxOn h₀
    (f:=fun w => Y w-p*w.1) (Y.continuous_of_finiteDimensional.sub
      (continuous_const.mul continuous_fst)).continuousOn
  choose X hX using he
  exact ⟨X,fun p => ⟨(hX p).1,fun w hw => (hX p).2 hw⟩⟩

namespace Face
variable (P : Face A Y)

def area := ∫ x in P.l..P.r, P.F x

theorem lr : P.l≤P.r := by
  obtain ⟨w,hw⟩ := P.nonempty
  exact (P.support w hw).1.trans (P.support w hw).2

theorem bounded : ∃ C>0, ∀ x∈Icc P.l P.r, |P.F x|≤C := by
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn Y.continuous_of_finiteDimensional.continuousOn
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx
  obtain ⟨w,hw,_,hy⟩ := P.att x hx
  rw [← hy,← Real.norm_eq_abs]
  exact (hC w hw).trans (le_max_left _ _)

theorem integrable : IntegrableOn P.F (Icc P.l P.r) := by
  obtain ⟨C,_,hC⟩ := P.bounded
  have h : IntegrableOn (fun _ : ℝ => C) (Icc P.l P.r) :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  apply h.integrable.mono' P.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
  exact hC x hx

theorem int (hx : x∈Icc P.l P.r) (hy : y∈Icc P.l P.r) :
    IntervalIntegrable P.F volume x y := by
  rw [intervalIntegrable_iff]
  exact P.integrable.mono_set (uIoc_subset_uIcc.trans
    (uIcc_subset_Icc hx hy))

theorem peak (h : Exposed A Y X) (p : ℝ) :
    (X p).1 ∈ Icc P.l P.r ∧ P.F (X p).1=Y (X p) ∧
    ∀ x ∈ Icc P.l P.r, P.F x ≤ Y (X p)+p*(x-(X p).1) := by
  have hb := P.support _ (h p).1
  have he (x : ℝ) (hx : x ∈ Icc P.l P.r) : P.F x ≤ Y (X p)+p*(x-(X p).1) := by
    obtain ⟨w,hw,hx',hy⟩ := P.att x hx
    have hj := (h p).2 w hw
    rw [hx',hy] at hj
    linarith only [hj]
  exact ⟨hb,le_antisymm (by simpa using he _ hb) (P.bound _ (h p).1),he⟩

theorem concave : ConcaveOn ℝ (Icc P.l P.r) P.F := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  obtain ⟨u,hu,rfl,h₁⟩ := P.att x hx
  obtain ⟨v,hv,rfl,h₂⟩ := P.att y hy
  simpa only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,h₁,h₂] using
    P.bound _ (P.convex hu hv ha hb he)

end Face

end Planar.KL
