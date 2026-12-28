import JSMix

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open scoped Pointwise
open JGTV
variable {A B : Set (Space n)}


theorem near_volumes (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (ha : 0<a) (b : ℝ) :
    ∃ C > 0, ∀ᶠ f in near n s, ∀ z, ∀ y ∈ Icc a b,
      |volume.real (H s u v f z y)-1| ≤ C*V.errorV s f := by
  obtain ⟨C,hC,hC'⟩ := near_relative hn hs h ha b
  refine ⟨C,hC,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hC'] with f hf hc hw
  intro z y hy
  have ht := ha.trans_le hy.1
  have hp := pow_pos (hc.2.2.second.pos _ ht) n
  have he := hw y hy
  rw [← profile_pow hf.1 hn,← H_volume hf.1 hn hc.1 hc.2.1 z ht,mul_div_cancel_left₀ _ hp.ne'] at he
  exact he

theorem near_bm (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C > 0, ∀ᶠ f in near n s, ∀ z, ∀ r ∈ Icc (0:ℝ) 1,
      volume.real (mix (H s u v f z u) (H s u v f z v) r) ∈ Icc 1 (1+C*V.errorV s f) := by
  obtain ⟨C,hC,hC'⟩ := near_volumes hn hs h h.lo v
  refine ⟨C,hC,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hC'] with f hf hc hw
  intro z r hr
  obtain ⟨hu,hv⟩ := H_unit hf.1 hn h.lo h.hi hc.1 z
  have ht (x : ℝ) (hx : 0<x) : PR.Solid (H s u v f z x) :=
    HG.body_solid hf.1 (scale_pos hf.1 hc.1) hc.2.1 z (MT.T_mem _ hx)
  refine ⟨mix_lb hn (ht u h.lo) (ht v (h.lo.trans h.hi)) hu hv hr,?_⟩
  obtain ⟨y,hy,hi⟩ := mix_sub hf.1 h.lo h.hi hc.2.1 z hr
  refine (measureReal_mono hi (ht y (h.lo.trans_le hy.1)).compact.measure_lt_top.ne).trans ?_
  linarith only [(abs_le.mp (hw z y hy)).2]

end Planar.JS
