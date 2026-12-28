import OKRangeV
import OKDiffV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

attribute [local instance] LB.unit_prob
theorem fold_est (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hγ : γ∈Icc (0:ℝ) 1)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) (hx : γ*small u b d e ≤ 1)
    (h₁ : γ*b≤1/4) (h₂ : -s*(γ*b) ≤ 1/2) (h₃ : Balance₂ s u b d e) :
    FP.dist s f ≤ allowance₂ s u b d e γ * γ := by
  have hg := hγ.1
  have hf := hpl.law
  have hM := hpl.peak hs hu hg
  have hp := hf.M_eq.1
  have hj := J1_pos hs
  obtain ⟨ρ,hr,h₀⟩ := fold_vertex (e:=e) hg hd hpl.vertex
  have hW := fold_solid hu hg he hd h hr
  obtain ⟨hq,hq'⟩ := balance_int₂ hs h₃ γ (M f)
  obtain ⟨hi,hdist⟩ := hpl.cost hs (mul_nonneg hg hb)
    (by linarith only [h₂]) hW h₀ (-NK.vec (γ*b)) hq hq'
  have hover := JGTV.overflow_le hf zero_lt_one (mul_nonneg hg hb) h₁ h₂ (fold u γ e d ρ)
  have hvol : volume.real (fold u γ e d ρ) ≤ V₀ u + γ*d := by
    have hl : fold u γ e d ρ ⊆ LB.slice u (γ*d) 1 := inter_subset_left
    simpa only [slice_volume hu (mul_nonneg hg hd) zero_le_one,one_pow,mul_one] using
      measureReal_mono (μ:=volume) hl (LB.compact ..).measure_lt_top.ne
  have hover := hover.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvol (by positivity : 0≤4*(M f*1^2))) (by positivity))
  have hi₁ := (cost_int₂ hs u b d e).const_mul (M f*γ*FG.J 1 s 0/2)
  have hi₂ := (JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul (M f*γ^2*C₂ u b d e)
  have hbound : (∫ y in Ioi 0, bal (q₂ u γ b d e (T s y)) (LB.slice u γ (T s y)) (folded u γ b e d ρ (T s y))*(M f*Real.exp (-y))) ≤
      ∫ y in Ioi 0, (M f*γ*FG.J 1 s 0/2) * (pdf s y*cost₂ u b d e (T s y)) +
        (M f*γ^2*C₂ u b d e) * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    refine (mul_le_mul_of_nonneg_right (fold_bound hγ (T_pos s hy) hu hb hd he h hx hr)
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hdist.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold allowance₂ price₂
  rw [ν_integral]
  unfold LB.pos JW.pos
  ring


theorem fold_local (hs : 0<1+2*s) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he' : 0≤e) (h₃ : Balance₂ s u b d e)
    (hr : (1+2*s)/2 * price₂ s u b d e < r) :
    ∀ᶠ q in around u, ∀ v f, Placed s q.1 q.2 v f → scoreA s f < r := by
  obtain ⟨hx,hy⟩ := wall_fix hs he' h₃
  rw [← rate_zero₂ hs hu] at hr
  have ht := ((local_cont₂ hs hu b d).tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show factor₂ s u b (out s b d u) (lean s b d u) 0 < r from
      by rwa [hx,hy]))
  have hc : ContinuousAt (fun q : ℝ×ℝ => q.2*lean s b d q.1*(1+q.1)) (u,0) := by
    unfold lean out rel;fun_prop
  have hc' : ContinuousAt (fun q : ℝ×ℝ => q.2*small q.1 b (out s b d q.1) (lean s b d q.1)) (u,0) := by
    unfold small lean out rel;fun_prop
  filter_upwards [around_good hu s b,ht,(hc'.tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show (0:ℝ)*small u b (out s b d u) (lean s b d u)<1 by norm_num)),(hc.tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show (0:ℝ)*lean s b d u*(1+u)<1 by norm_num))] with q hq he h' h
  obtain ⟨hq,hγ,hγ',ha',hb'⟩ := hq
  obtain ⟨h₁,h₂,h₄⟩ := wall_ok hs hd q.1 b
  intro v f hpl
  exact (to_score hpl hs hq hγ (fold_est hpl hs hq ⟨hγ.le,hγ'⟩ hb h₁ h₂ h.le h'.le ha' hb' h₄)).trans_lt he


end Planar.OK
