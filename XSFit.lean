import XSArea
import XSControl
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

open HG
variable {B I : ℝ}

structure Reference (s u c : ℝ) (X : Set E) (f : E → ℝ) : Prop where
  law : Law s f
  peak : M f=1/mass s u c
  near : ∀ y>0, delta (shell X 0 (T s y)) (level f y) ≤ T s y*c

theorem reference (h : Tile s A γ f) (hs : 0<1+2*s) (S : KG.Profile A)
    (hv : volume.real A=1) (hg : 0≤γ) : Reference s 1 (S.width*γ) (pull A) f := by
  refine ⟨h.law,h.peak hs S hv hg,?_⟩
  intro y hy
  have ht := T_pos s hy
  have hX := solid S hv
  have hV : volume.real (pull A) = V₀ 1 := by rw [vol_pull S.compact,hv];norm_num [V₀]
  rw [h.levels _ hy.le]
  have hi : shell (pull A) 0 (T s y) ⊆ body A γ (T s y) := by
    rw [←dilation,body_eq A γ ht.le]
    exact fun q hq => ⟨_,hq,0,PX.vertical_mem.mpr ⟨rfl,le_rfl,hg⟩,add_zero _⟩
  apply (KT.nested (shell_compact hX _ _) (body_compact S.compact γ _) (Or.inl hi)).trans
  have hw := measureReal_mono (μ:=volume) hi (body_compact S.compact γ _).measure_lt_top.ne
  rw [abs_of_nonpos (sub_nonpos.mpr hw),neg_sub,vol hV ht,area S hv hg ht]
  ring_nf
  exact le_rfl

theorem good (hX : Solid X) (H : Reference s u c X f) (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) (hc' : c≤1)
    (hg : Law s g) (he : tv f g ≤ C*c) (ht : 1≤t) (ht' : t≤3) :
    ∃ y∈Ioo t (t+1), M f*Real.exp (-y) ≠ M g ∧
      delta (shell X 0 (T s y)) (HI.slice g (M f) y) ≤ budget s u C*c := by
  have hf := H.law
  have hM := H.peak
  have hm : 1/mass s u 1 ≤ M f := by
    rw [hM]
    exact one_div_le_one_div_of_le (mass_pos hs hu hc)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (J1pos hs).le))

  obtain ⟨y,hy,hr,h⟩ := HI.good hf.M_eq.1 hf hg t
  have hy' := zero_lt_one.trans (ht.trans_lt hy.1)
  have hl' : HI.slice f (M f) y = level f y := rfl
  rw [hl'] at h
  have hm' := mul_le_mul hm
    (Real.exp_le_exp.mpr (show (-4:ℝ) ≤ -(t+1) by linarith)) (Real.exp_pos _).le hf.M_eq.1.le
  have hb := (mul_le_mul_of_nonneg_left hm' (delta_nn (level f y)
    (HI.slice g (M f) y))).trans (h.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hp := mul_pos (one_div_pos.mpr (mass_pos hs hu zero_le_one)) (Real.exp_pos (-4))
  refine ⟨y,hy,hr,(delta_triangle (shell_compact hX _ _) (hf.level_compact y)
    (show IsCompact (HI.slice g (M f) y) from
      hg.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _)))).trans ?_⟩
  rw [budget,add_mul,div_mul_eq_mul_div,mul_assoc (2:ℝ)]
  exact add_le_add ((H.near y hy').trans (mul_le_mul_of_nonneg_right
    ((T_strict s).monotone (by linarith only [hy.2,ht'])) hc)) ((le_div_iff₀ hp).mpr hb)

theorem two_levels (hX : Solid X) (harea : volume.real X=V₀ u) (H : Reference s u c X f) (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) (hc' : c≤1)
    (hD : budget s u C*c < Vmin u s) (hg : Law s g) (he : tv f g ≤ C*c)
    (hK : PR.Solid K) (h₀ : 0∈K) (hG : g = TD.gauge s (M g) K z) :
    ∃ I B, PairRead X s u (T (-s) (shift f g)) (Real.exp (-s*shift f g))
      (budget s u C*c) K z I B := by
  let τ := shift f g
  have hf := H.law
  obtain ⟨y,hy,hr,hU⟩ := good hX H hs hu hc hc' hg he le_rfl (by norm_num)
  obtain ⟨v,hv,_,hV⟩ := good hX H hs hu hc hc' hg he (by norm_num) (le_refl 3)
  norm_num at hy hv
  have hmf := hf.M_eq.1
  have hmg := hg.M_eq.1
  have hshift (t : ℝ) : M f * Real.exp (-t) = M g * Real.exp (-(τ+t)) := by
    rw [neg_add,Real.exp_add,← mul_assoc]
    have hx : M g * Real.exp (-τ) = M f := by
      rw [show -τ = Real.log (M f) - Real.log (M g) by unfold τ shift;ring,
        Real.exp_sub,Real.exp_log hmf,Real.exp_log hmg,mul_div_cancel₀ _ hmg.ne']
    rw [hx]
  have hτ : 0 < τ + y := by
    rcases lt_or_gt_of_ne hr with hh|hh
    · rw [hshift y] at hh
      have ht : Real.exp (-(τ+y)) < 1 := (mul_lt_mul_left hmg).mp (by simpa using hh)
      linarith only [Real.exp_lt_one_iff.mp ht]
    have he' : HI.slice g (M f) y = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      exact fun x hx => (not_le.mpr hh)
        ((show M f*Real.exp (-y) ≤ g x from hx).trans (hg.M_eq.2 x))
    rw [he',delta_empty,vol harea (T_pos s (zero_lt_one.trans hy.1))] at hU
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (T_pos s one_pos).le ((T_strict s).monotone hy.1.le) 2) (vol_pos hu).le
    exact (not_le.mpr hD (ht.trans hU)).elim
  have hlevel (t : ℝ) (ht : 0<τ+t) :
      HI.slice g (M f) t = shell K z (Real.exp (-s*τ)*(T (-s) τ+T s t)) := by
    ext x
    rw [HI.slice,mem_setOf_eq,hshift t]
    have hw := (congrArg (fun F => M g * Real.exp (-(τ+t)) ≤ F x) hG).to_iff.trans
      (TD.level_gauge hmg hK h₀ ht)
    simpa only [shift_add] using hw
  rw [hlevel y hτ] at hU
  rw [hlevel v (by linarith only [hτ,hy.2,hv.1])] at hV

  have hp := T_pos s hτ
  rw [shift_add] at hp
  exact ⟨_,_,(T_strict s).monotone hy.1.le,(T_strict s).monotone hv.2.le,
    sub_le_sub ((T_strict s).monotone hv.1.le) ((T_strict s).monotone hy.2.le),
    hp,hU,hV⟩

theorem control (hX : Solid X) (harea : volume.real X=V₀ u) (hz : 0∈X) (hs : 0<1+2*s) (hu : 0<u) (hC : 0<C) :
    ∃ D>0, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ f, Reference s u c X f → ∀ (g : E → ℝ), Law s g →
      tv f g ≤ C*c → ∀ (z : E) (K : Set E), Solid K → 0∈K →
      g=TD.gauge s (M g) K z →
        |T (-s) (shift f g)| ≤ D*c ∧ ‖z‖ ≤ D*c := by
  obtain ⟨R,hR⟩ := (shell_compact hX 0 (T s 4)).isBounded.subset_closedBall 0
  let R' := max 1 R
  have hR' : 0<R' := zero_lt_one.trans_le (le_max_left _ _)
  have hb := hR.trans (Metric.closedBall_subset_closedBall (show R≤R' from le_max_right _ _))
  have hB := budget_pos hs hu hC
  have hV := Vmin_pos hu s
  have hZ : 0<vertexC s u R' := div_pos (by positivity) (mul_pos (gap_pos s) hV)
  let D := max (shiftC s u) (vertexC s u R')*budget s u C
  have hD : 0<D := mul_pos (hZ.trans_le (le_max_right _ _)) hB
  have hw : Tendsto (fun c : ℝ => budget s u C*c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0)
      from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (budget s u C)
  have h₁ := ((hw.div_const (V₀ u*T s 1)).const_mul 2).div_const (sep s)
  have h₂ := hw.const_mul (shiftC s u)
  rw [zero_div,mul_zero,zero_div] at h₁
  rw [mul_zero] at h₂

  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,hw.eventually (eventually_lt_nhds
    (show 0<Vmin u s/8 by positivity)),mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds zero_lt_one),
    h₁.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
    h₂.eventually (eventually_lt_nhds zero_lt_one)] with c hc hd ht ha hb'
  intro f H g hg he z K hK h₀ hG
  have hp := (show 0<c from hc).le
  obtain ⟨I,B,h⟩ := two_levels hX harea H hs hu hp (le_of_lt ht) (lt_trans hd (by linarith only [hV]))
    hg he hK h₀ hG
  obtain ⟨hτ,hfit⟩ := h.solve_fit hX harea hu (Real.exp_pos _) hK (le_of_lt ha) (le_of_lt hb')
  have hz := h.vertex harea hX hz hu (Real.exp_pos _) hK (le_of_lt hd) hR' hb hfit
  unfold D
  rw [mul_assoc]
  exact ⟨hτ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB.le hp)),
    hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hB.le hp))⟩


end Planar.XS
