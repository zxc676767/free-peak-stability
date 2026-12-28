import NCConstants
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

variable {F : ℕ → Space n → ℝ} {ε : ℕ → ℝ}

theorem sequence_budget (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j) :
    let c := ceiling n s u v
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) atTop (𝓝 c) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto (fun j => FP.dist s (F j)/Real.sqrt (V.errorV s (F j))) atTop (𝓝 c) := by
  obtain ⟨hp,hl,_,hu,_⟩ := bounds hn hs h
  have hn' : 0<n := by omega
  have he (j) : 0≤V.errorV s (F j) := sub_nonneg.mpr ((hf j).var_sharp hn' hs).1
  have h₀ (j) (hz : V.errorV s (F j)=0) : FP.dist s (F j)=0 := by
    have hd := FP.bounds (hf j) hn' hs
    exact le_antisymm (hd.2.trans_eq ((V.zero_dist (hf j) hn' hs).mpr hz)) hd.1
  have hv := squeeze_zero he hb ht
  have hc := hp.trans_le hl
  refine JD.budget (F:=fun j => FP.dist s (F j)) hc he hε hb h₀ ?_
  intro b hb'
  obtain ⟨ρ,hρ,hb''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu b hb')
  filter_upwards [hv.eventually (eventually_lt_nhds hρ)] with j hj
  simp only [JD.quotient]
  rcases (he j).eq_or_lt with hz|hz
  · rw [h₀ j hz.symm,zero_div];exact hc.trans hb'
  have h' : FP.dist s (F j) ≤ FP.modulus n s (V.errorV s (F j)) := by
    refine le_csSup ?_ ⟨F j,hf j,le_rfl,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact JGTV.dist_le_one hg hn' hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h' (Real.sqrt_nonneg _)) (hb'' ⟨hz,hj⟩)

theorem near_sequence (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) 
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j)
    (h₁ : Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1)) :
    Tendsto F atTop (near n s) := by
  have hn' : 0<n := by omega
  have hv := squeeze_zero (fun j => show 0≤V.errorV s (F j) from
    sub_nonneg.mpr ((hf j).var_sharp hn' hs).1) hb ht
  have he := JD.positive_deficits (e:=fun j => V.errorV s (F j)) hε h₁
  apply tendsto_iff_forall_eventually_mem.mpr
  intro A hA
  obtain ⟨ρ,hρ,ha⟩ := near_iff.mp (show ∀ᶠ f in near n s, f∈A from hA)
  filter_upwards [he,hv.eventually (eventually_lt_nhds hρ)] with j hj hj'
  exact ha _ (hf j) ⟨hj,hj'⟩

theorem rescale {D E : ℕ → ℝ} {c : ℝ} (hp : ∀ j, 0<ε j) (he : ∀ j, 0<E j)
    (h : Tendsto (fun j => E j/ε j) atTop (𝓝 1)) :
    Tendsto (fun j => D j/Real.sqrt (ε j)) atTop (𝓝 c) ↔
    Tendsto (fun j => D j/Real.sqrt (E j)) atTop (𝓝 c) := by
  have ht := h.sqrt
  rw [Real.sqrt_one] at ht
  constructor
  · intro hd
    have hh := hd.div ht one_ne_zero
    rw [div_one] at hh
    refine hh.congr fun j => ?_
    rw [Pi.div_apply,Real.sqrt_div (he j).le,div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (hp j)).ne']
  · intro hd
    have hh := hd.mul ht
    rw [mul_one] at hh
    refine hh.congr fun j => ?_
    rw [Real.sqrt_div (he j).le,←mul_div_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (he j)).ne']
end Planar.NC
