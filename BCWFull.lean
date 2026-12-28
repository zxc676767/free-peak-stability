import BCWPatches
import BCWFrame
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open YH BAT BAV
variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}


theorem full (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (h₀ : 0∈K) (hp : PR.Solid P) (hf : Facets K v h m)
    (hfit : BBW.Fit s C K P β x) :
    BCL.bill s v h (fun i => supVal P (v i)) m c β x ≤ 2*C*volume.real K := by
  obtain ⟨hh,q,o,E,z₀,ha,hq,hr,hz,hj,he,hm⟩ := hf
  have htest (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      t^n*BCL.bill s v h (fun i => supVal P (v i)) m c β x ≤ 2*C*volume.real K := by
    obtain ⟨w,h₁,_,h₃,hw,_,hv⟩ := BCF.exhaust hk hh ha hq hr hz hj he ht
    have hl := patches hn hs hc hk h₀ hp ha w (fun i => by rw [h₁,hq]) hw hfit
    refine le_trans (le_of_eq ?_) ((mono (m:=fun i => t^n*m i) hn hs hc ?_).trans hl)
    · unfold BCL.bill
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm)
    intro i
    refine le_trans (le_of_eq ?_) (weight_ge (w i) (h i))
    dsimp only
    rw [hm,hv,h₃,mul_div_assoc]
  have ht : Tendsto (fun t => t^n*BCL.bill s v h (fun i => supVal P (v i)) m c β x) (𝓝[<] (1:ℝ))
      (𝓝 (1^n*BCL.bill s v h (fun i => supVal P (v i)) m c β x)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1))).pow n |>.mul_const _
  rw [one_pow,one_mul] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin, (show ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t from
    (show ∀ᶠ t in 𝓝 (1:ℝ), 0<t from Ioi_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with t h₁ h₀
  exact htest t ⟨h₀,h₁⟩

end Planar.BCW

