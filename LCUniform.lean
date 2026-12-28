import LCBound
import LCHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def pScale (s d : ℝ) := Real.exp (-s*time (-s) d)
def peakW (s u γ d : ℝ) := weight s (pScale s d) ((1/mass s u γ)*Real.exp (time (-s) d))
def weight0 (s u : ℝ) := weight s 1 (1/mass s u 0)

theorem weight0_pos (hs : 0<1+2*s) (hu : 0<u) : 0<weight0 s u :=
  weight_pos hs one_pos (one_div_pos.mpr (mass_pos hs hu le_rfl))

theorem peakW_eq (hs : 0<1+2*s) (hu : 0<u) (hγ : 0<γ)
    (hτ : τ = shift (lawFn s u γ) g) (hg : Law s g) :
    peakW s u γ (T (-s) τ) = weight s (Real.exp (-s*τ)) (M g) := by
  obtain ⟨hf,hm,_⟩ := normalized hs hu hγ.le
  rw [peakW,pScale,time_T,← hm,hτ,shift,Real.exp_sub,Real.exp_log hg.M_eq.1,
    Real.exp_log hf.M_eq.1,mul_div_cancel₀ _ hf.M_eq.1.ne']

theorem uniform (hs : 0<1+2*s) (hu : 0<u) (D : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) (hr : r<weight0 s u) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ d, |d|≤D*γ → P (pScale s d*γ) ∧ r<peakW s u γ d := by
  have h₁ : Tendsto Prod.fst near (𝓝[>] (0:ℝ)) := tendsto_fst
  have h₂ : Tendsto Prod.snd near (𝓝 (0:ℝ)) := tendsto_snd
  have hγ := h₁.mono_right nhdsWithin_le_nhds
  have ht := (time_cont (-s)).tendsto.comp h₂
  have he : time (-s) 0=0 := by simp [time]
  rw [he] at ht
  have hp : Tendsto (fun q => pScale s q.2) near (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (ht.const_mul (-s)).rexp

  have hw : Tendsto (fun q => peakW s u q.1 q.2) near (𝓝 (weight0 s u)) := by
    have hc : Continuous (mass s u) := by unfold mass;fun_prop
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).div ((hc.tendsto 0).comp hγ)
      (mass_pos hs hu le_rfl).ne').mul ht.rexp
    rw [Real.exp_zero,mul_one] at h
    exact (h.mul_const (FG.J 1 s 0)).div (hp.const_mul 2) (by norm_num)
  have hx : Tendsto (fun q => pScale s q.2*q.1) near (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hp.mul hγ,?_⟩
    exact (h₁.eventually self_mem_nhdsWithin).mono fun q hq => mul_pos (Real.exp_pos _) hq
  exact thin D ((hx.eventually hP).and (hw.eventually (eventually_gt_nhds hr)))

end Planar.LB
