import ZUResult
import XTApplication

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {n : ℕ} {A B K P Q : Set (Space n)} {p q : Space n}
  {s u v y z : ℝ} {f g : Space n → ℝ}

private theorem delta_zero (hp : IsCompact P) (hq : IsCompact Q)
    (he : volume.real P=0 ∨ volume.real Q=0) :
    delta P Q ≤ |volume.real P-volume.real Q| := by
  have ha := measureReal_mono (μ:=volume) (show P \ Q ⊆ P from diff_subset) hp.measure_lt_top.ne
  have hb := measureReal_mono (μ:=volume) (show Q \ P ⊆ Q from diff_subset) hq.measure_lt_top.ne
  refine (add_le_add ha hb).trans ?_
  rcases he with h|h
  · rw [h,zero_add,zero_sub,abs_neg]
    exact le_abs_self _
  rw [h,add_zero,sub_zero]
  exact le_abs_self _

private theorem nested (hk : PR.Solid K) (hz : 0∈K)
    (hp : IsCompact P ∧ (volume.real P=0 ∨ ∃ u>0, P=shell K p u))
    (hq : IsCompact Q ∧ (volume.real Q=0 ∨ ∃ u>0, Q=shell K q u)) :
    delta P (shell Q (p-q) 1) ≤ |volume.real P-volume.real Q| := by
  have hq' : IsCompact (shell Q (p-q) 1) := hq.1.image (by fun_prop)
  have hv : volume.real (shell Q (p-q) 1) = volume.real Q := by
    rw [shell_vol _ _ zero_le_one,one_pow,one_mul]
  rw [←hv]
  rcases hp.2 with h|⟨a,ha,h⟩
  · exact delta_zero hp.1 hq' (Or.inl h)
  rcases hq.2 with e|⟨b,hb,e⟩
  · exact delta_zero hp.1 hq' (Or.inr (hv.trans e))
  refine KT.nested hp.1 hq' ?_
  have ht : shell (shell K q b) (p-q) 1 = shell K p b := by
    simp only [shell,image_image,one_smul,←add_assoc,sub_add_cancel]
  rw [h,e,ht]
  exact (le_total a b).imp (shell_mono hk hz ha) (shell_mono hk hz hb)

theorem align (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : Law s g) (hm : mean g = Center.mu n s)
    (ha : IsCompact A) (hb : IsCompact B) (hu : 0<u) (hv : 0<v) (y z : ℝ) :
    let P := u • HI.slice g (M f) y
    let Q := v • HI.slice g (M f) z
    ∃ w, delta A (shell B w 1) ≤ delta A P + delta B Q + |volume.real P-volume.real Q| := by
  obtain ⟨x,K,hk,h₀,_,he⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,hm⟩
  have hp := XU.classify hn hf.M_eq.1 hg hk h₀ he hu y
  have hq := XU.classify hn hf.M_eq.1 hg hk h₀ he hv z
  let P := u • HI.slice g (M f) y
  let Q := v • HI.slice g (M f) z
  let w := u • x-v • x
  have hQ : IsCompact (shell Q w 1) := hq.1.image (by fun_prop)
  have hB : IsCompact (shell B w 1) := hb.image (by fun_prop)
  have h₁ := delta_triangle ha hp.1 hB
  have h₂ := delta_triangle hp.1 hQ hB
  have h₃ : delta P (shell Q w 1) ≤ |volume.real P-volume.real Q| := nested hk h₀ hp hq
  rw [delta_shell _ _ _ one_pos,one_pow,one_mul,delta_symm Q B] at h₂
  exact ⟨w,by linarith only [h₁,h₂,h₃]⟩

end Planar.ZZ
