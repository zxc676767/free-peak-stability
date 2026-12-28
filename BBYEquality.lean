import BBYUpper
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


variable {R D : ℕ → ℝ}

theorem near_iff (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (ht : ∀ᶠ j in atTop, 0<D j) :
    Tendsto (fun j => excess n s (R j) (D j)) atTop (𝓝 0) ↔
      Tendsto (fun j => distance n s (-c) (R j) (D j)) atTop (𝓝 0) := by
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hd := YJ.flip hc
    have hs' : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ<min (-c+1) (1- -c) :=
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds
        (lt_min (by linarith only [hd.1]) (by linarith only [hd.2])))
    have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hg,hi⟩ :=
      (hp.and (hs'.and ((oscillation_zero hn hs hd).eventually_lt_const hε))).exists
    have hl : -c-δ∈Ioo (-1:ℝ) 1 :=
      ⟨by linarith only [(lt_min_iff.mp hg).1],by linarith only [hd.2,hδ]⟩
    have hr : -c+δ∈Ioo (-1:ℝ) 1 :=
      ⟨by linarith only [hd.1,hδ],by linarith only [(lt_min_iff.mp hg).2]⟩
    filter_upwards [ht,h.eventually_lt_const (mul_pos hδ (sub_pos.mpr hi))] with j hj hj'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤distance n s (-c) (R j) (D j) by
      unfold distance; positivity)]
    exact lt_of_mul_lt_mul_left (by linarith only [stability hn hs hc hb (R j) hj hδ hl hr,hj']) hδ.le
  intro h
  have hi := h.const_mul 2
  rw [mul_zero] at hi
  exact squeeze_zero' (ht.mono fun j hj => (envelope hn hs hc hb (R j) hj).1)
    (ht.mono fun j hj => (envelope hn hs hc hb (R j) hj).2) hi

theorem parameters (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    Tendsto (fun j => distance n s c (R j) (D j)) atTop (𝓝 0) ↔
      Tendsto R atTop (𝓝 (a n s c)) ∧ Tendsto D atTop (𝓝 (depth n s c)) := by
  have hh : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he : Tendsto (fun j => slope n (D j)) atTop (𝓝 (aStar n s c)) ↔
      Tendsto D atTop (𝓝 (depth n s c)) := by
    rw [←slope_depth hn hs]
    constructor
    · intro h
      have hi := (h.mul_const (n:ℝ)).div_const ((n:ℝ)-1)
      have id' (x : ℝ) : slope n x*n/((n:ℝ)-1)=x := by rw [slope];field_simp
      simpa only [id'] using hi
    intro h
    exact (h.mul_const ((n:ℝ)-1)).div_const (n:ℝ)
  rw [←he,tendsto_iff_dist_tendsto_zero (f:=R),
    tendsto_iff_dist_tendsto_zero (f:=fun j => slope n (D j))]
  simp only [Real.dist_eq,distance]
  constructor
  · intro h
    exact ⟨squeeze_zero (fun _ => abs_nonneg _)
      (fun _ => le_add_of_nonneg_right (abs_nonneg _)) h,
      squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_add_of_nonneg_left (abs_nonneg _)) h⟩
  rintro ⟨h₁,h₂⟩
  simpa only [add_zero] using h₁.add h₂

/-- No a priori upper bound on either sequence of fitting depths is required. -/
theorem asymptotic (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (ht : ∀ᶠ j in atTop, 0<D j) :
    Tendsto (fun j => max (pos n s (R j) (D j)) (neg n s (R j) (D j))) atTop
      (𝓝 (FG.J n s 0*IDE.score n s 0 1 1/2)) ↔
      Tendsto R atTop (𝓝 (a n s (-c))) ∧ Tendsto D atTop (𝓝 (depth n s (-c))) := by
  rw [←parameters hn hs,←near_iff hn hs hc hb ht]
  have hJ := FG.J_pos hs
  constructor
  · intro h
    have hi := ((h.const_mul 2).div_const (FG.J n s 0)).sub_const (IDE.score n s 0 1 1)
    rw [show 2*(FG.J n s 0*IDE.score n s 0 1 1/2)/FG.J n s 0-IDE.score n s 0 1 1=0 by field_simp] at hi
    exact hi
  intro h
  have hi := ((h.add_const (IDE.score n s 0 1 1)).const_mul (FG.J n s 0)).div_const 2
  have he (r t : ℝ) : FG.J n s 0*(excess n s r t+IDE.score n s 0 1 1)/2 =
      max (pos n s r t) (neg n s r t) := by
    rw [excess,sub_add_cancel]
    field_simp
  simpa only [he,zero_add] using hi

end Planar.BBY
