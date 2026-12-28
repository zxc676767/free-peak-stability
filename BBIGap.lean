import BBIExact
import KMGlobal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

open Dimension

theorem score_bound : IDE.score 3 0 0 1 1 < 331/1000 := by
  have hn : 1<3 := by decide
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs le_rfl zero_le_one zero_le_one
  have hx : price 3 0 (-c)<150/1000 := by
    rw [(BBJ.ordinary (YJ.flip hc)).2]
    change BBK.p (b 3 0 (-c)) < _
    have h : BBK.p 3 < 150/1000 := by unfold BBK.p;linarith only [BBK.x3.2]
    rcases le_total (b 3 0 (-c)) 3 with he|he
    · exact lt_of_le_of_lt (BBL.p_inc he right_mem_Iic he) h
    exact lt_of_le_of_lt (BBL.p_dec left_mem_Ici he he) h
  have hz := (marked_range hc hb).2.2.2
  rw [IDE.score_eq hn hs le_rfl zero_le_one zero_le_one hc hb,IDE.payoff]
  linarith only [hx,hz]

theorem ceiling (hε : ε∈Ioo (0:ℝ) 1) : boundaryCoeff 3 0 ε < 51/1000 := by
  have h : multiplier 3 ε < 154/1000 := by
    unfold multiplier
    have hp := hε.1
    apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr
    norm_num [Nat.factorial]
    linarith only [pow_le_one₀ hε.1.le hε.2.le (n:=3)]
  have hs := (scores (show 1<3 by decide) (show 0<1+((3:ℕ):ℝ)*0 by norm_num))
  exact (mul_lt_mul_of_pos_right h (hs.1.trans hs.2)).trans
    ((mul_lt_mul_of_pos_left score_bound (by norm_num : (0:ℝ)<154/1000)).trans (by norm_num))

theorem uniform_gap (hε : ε∈Ioo (0:ℝ) 1) {G : ℝ → Space 3 → ℝ}
    (ht : Tendsto (fun b => FP.dist 0 (G b)/Real.sqrt b) (𝓝[>] 0) (𝓝 (boundaryCoeff 3 0 ε))) :
    ∀ᶠ b in 𝓝[>] (0:ℝ),
      FP.dist 0 (G b) + 21/100*Real.sqrt b < FP.modulus 3 0 b := by
  obtain ⟨a,ha,hu⟩ := JW.Patch.three_uniform
  filter_upwards [ht.eventually_lt_const (ceiling hε),hu,eventually_mem_nhdsWithin]
    with b h₁ h₂ h₃
  have hr := Real.sqrt_pos.mpr (show 0<b from h₃)
  have h : FP.dist 0 (G b)/Real.sqrt b + 21/100 < FP.modulus 3 0 b/Real.sqrt b := by
    linarith only [h₁,h₂,ha]
  linarith only [(lt_div_iff₀ hr).mp h,div_mul_cancel₀ (FP.dist 0 (G b)) hr.ne']

end Planar.BBI
