import NNInvariant

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open HG BL

variable [Fintype ι] {q : Space (n+1)} (F : Frame (D i))

theorem area_pos (hk : IsCompact (cell D h)) (hi : Facet D h i) :
    0<F.area h := by
  obtain ⟨x,hx⟩ := F.strict hi
  have hh : cell F.rows (F.ht h)∈𝓝 x := by
    refine eventually_all.mpr ?_
    intro j
    exact (F.rows j).continuous.continuousAt.tendsto.eventually_lt_const (hx j) |>.mono
      fun _ h => h.le
  exact div_pos (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hh).ne'
    (F.compact hk).measure_lt_top.ne) F.pos

theorem separated (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i) (d : ι → ℝ) (ha : 0<a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (z : Space (n+1)) (V : Set (Space (n+1))),
      (∀ x∈V, D i x ≤ D i z+h i+t*(d i-a)) →
      (a*F.area h)/2 < delta (shell (cell D (h+t • d)) z 1) V/t := by
  let b := fun j => if j=i then d j-a else d j
  have he : ∀ j, j≠i → b j=d j := fun j hj => if_neg hj
  have ht := F.single hk hp hi he
  rw [show d i-b i=a by simp [b]] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_const_lt
    (half_lt_self (mul_pos ha (area_pos F hk hi)))] with t ht₀ hlow
  change 0<t at ht₀
  intro z V hv
  let A := cell D (h+t • d)
  let B := cell D (h+t • b)
  have hc : IsCompact A := compact_any hk hp _
  have hb : IsCompact B := compact_any hk hp _
  have hs : B ⊆ A := by
    refine mono fun j => add_le_add_left (mul_le_mul_of_nonneg_left ?_ ht₀.le) _
    change b j ≤ d j
    unfold b
    split <;> linarith
  have ht' : shell B z 1 ⊆ shell A z 1 := image_mono hs
  have hm : shell A z 1 \ shell B z 1 ⊆ shell A z 1 \ V := by
    rintro _ ⟨⟨x,hx,rfl⟩,hu⟩
    refine ⟨⟨x,hx,rfl⟩,fun hw => hu ⟨x,?_,rfl⟩⟩
    intro j
    by_cases hj : j=i
    · subst j
      have hh := hv _ hw
      dsimp only at hh
      rw [one_smul,map_add] at hh
      simpa [b] using (show D i x ≤ h i+t*(d i-a) by linarith only [hh])
    simpa [he j hj] using hx j
  have hc' : IsCompact (shell A z 1) := hc.image (by fun_prop)
  have hb' : IsCompact (shell B z 1) := hb.image (by fun_prop)
  have hl := measureReal_mono hm ((measure_mono diff_subset).trans_lt (hc'.measure_lt_top (μ:=volume))).ne
  rw [measureReal_diff ht' hb'.measurableSet hc'.measure_lt_top.ne,
    shell_vol _ _ zero_le_one,shell_vol _ _ zero_le_one,one_pow,one_mul,one_mul] at hl
  exact hlow.trans_le (div_le_div_of_nonneg_right
    (hl.trans (le_add_of_nonneg_right measureReal_nonneg)) ht₀.le)

end Planar.NN
