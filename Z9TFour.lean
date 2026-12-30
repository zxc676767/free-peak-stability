import Z9TCov
import Z9TMoments
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1

variable {X W : ℝ → ℝ}


theorem four (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n) (hc : Contract f) :
    Four f b w := by
  obtain ⟨hy,iy,ey⟩ := Y_rank hn hf hv hb hw
  obtain ⟨hg,ig,eg⟩ := gamma_rank hn
  have hd : Rank (fun u => gammaQ n u-Y f w u) :=
    ⟨hc.mono hw,hg.int.sub hy.int,
      by rw [integral_sub hg.int hy.int,hg.zero,hy.zero,sub_zero]⟩
  refine ⟨?_,?_,fun p hp => hy.concave hp,?_⟩
  · intro p hp
    have he := hd.nn hp
    rw [tail,integral_sub hg.int.integrableOn hy.int.integrableOn] at he
    exact sub_nonneg.mp he
  · intro p hp
    exact hy.positive hp (by rw [ey,hb]; positivity)
  intro p hp
  have he := square_difference hy hg iy ig (hc.mono hw) hp
  rw [ey,eg] at he
  exact he

end Planar.Z9T