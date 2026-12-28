import QPChart

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.PL
open QP
variable {n : ℕ} {a b C : ℝ}

def OneDim : Prop := ∀ {a b : ℝ} {f g h : ℝ → ℝ}, 0 < a → 0 < b → a+b=1 →
  Measurable f → Measurable g → Measurable h →
  (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
  BddAbove (Set.range f) → BddAbove (Set.range g) →
  Integrable f → Integrable g → Integrable h →
  (∀ x y, (f x)^a*(g y)^b ≤ h (a*x+b*y)) →
  (∫ x, f x)^a*(∫ x, g x)^b ≤ ∫ x, h x

structure Box (f : Vec n → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  bound : ∃ (K : Set (Vec n)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
    ∀ x, f x ≤ K.indicator (fun _ => C) x

theorem Box.int {f : Vec n → ℝ} (hf : Box f) : Integrable f := by
  obtain ⟨K,C,hK,_,he⟩ := hf.bound
  have hi : IntegrableOn (fun _ : Vec n => C) K := integrableOn_const.mpr (.inr hK.measure_lt_top)
  exact (hi.integrable_indicator hK.measurableSet).mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn x)];exact he x)

def slice (f : Vec (n+1) → ℝ) (x : ℝ) (y : Vec n) := f ((hd n).symm (x,y))
def avg (f : Vec (n+1) → ℝ) (x : ℝ) := ∫ y, slice f x y
def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

theorem tail_hd (x : ℝ) (y : Vec n) : tail ((hd n).symm (x,y)) = y := by
  have he := (hd n).apply_symm_apply (x,y)
  rw [hd_apply] at he
  exact congrArg Prod.snd he

variable {f : Vec (n+1) → ℝ}

theorem Box.project (hf : Box f) :
    ∃ (K : Set (Vec n)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
    ∀ x y, slice f x y ≤ K.indicator (fun _ => C) y := by
  obtain ⟨K,C,hK,hC,he⟩ := hf.bound
  refine ⟨tail '' K,C,hK.image (by unfold tail;fun_prop),hC,fun x y => (he _).trans ?_⟩
  by_cases h : (hd n).symm (x,y) ∈ K
  · have hy : y ∈ tail '' K := ⟨_,h,tail_hd x y⟩
    simp [h,hy]
  · rw [indicator_of_not_mem h]
    exact indicator_nonneg (fun _ _ => hC) _

theorem Box.cut (hf : Box f) (x : ℝ) : Box (slice f x) := by
  obtain ⟨K,C,hK,hC,he⟩ := hf.project
  exact ⟨hf.meas.comp ((hd n).symm.measurable.comp (measurable_const.prodMk measurable_id)),
    fun _ => hf.nn _,K,C,hK,hC,he x⟩

end Planar.PL
