import LUWeighted
import LWSharp
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open LW HG BL

theorem required (hn : 2≤n) {K : ℝ}
    (h : ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      volume.real A=1 → volume.real B=1 →
      ∃ w, (n:ℝ)*(1/2)*(delta (shell A w 1) B)^2 ≤
        K*(volume.real (JS.mix A B (1/2))-1)) : 8*(n:ℝ) ≤ K := by
  have ht : Tendsto (fun d : ℝ => 8*(n:ℝ)*(1-d)) (𝓝[>] 0) (𝓝 (8*(n:ℝ))) := by
    simpa using (show Continuous (fun d : ℝ => 8*(n:ℝ)*(1-d)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with d hd hd'
  have hp : 0<d := hd
  have hs : d<1/2 := hd'
  obtain ⟨A,B,ha,hb,hA,hB,hm,he⟩ := LW.sharp hn hp hs.le
  obtain ⟨w,hw⟩ := h _ _ ha hb hA hB
  have hl : 2*d ≤ delta (shell A w 1) B := hm.2 ⟨w,rfl⟩
  have hu := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (by positivity : 0≤(n:ℝ)*(1/2))).trans hw
  rw [(he _ (by norm_num)).1,← mul_div_assoc K,le_div_iff₀ (by linarith : 0<1-d)] at hu
  apply (mul_le_mul_right (by positivity : 0<d^2)).mp
  linarith only [hu]

end Planar.LU
