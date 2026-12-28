import BERScalar
import BENClip
import BEISmall
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BER
open Dimension ND NP NJ OQ OP BEM
variable {m : ℕ} {K A B C D U V W X Y Z : Set (Space (m+2))} {p : Space (m+2)}
  {N R b z a τ M s c k r ε g e q : ℝ}

set_option maxHeartbeats 1100000 in
theorem tail_test (hk : PR.Solid K) (hi : 0∈interior K) (hv : volume.real K=1)
    (hh : BEA.Built s c K A B X p ε M τ) (hz : 0∈interior X) (hm : 0≤M)
    (ht : 0<τ) (hs : τ*M≤1/2) (hX : ∀ p,supVal K p=1 → |supVal X p-1|≤r)
    (ht' : 0≤k) (hc : PR.Solid C) (hd : PR.Solid D) (hu' : PR.Solid U)
    (hv' : PR.Solid V) (hw : PR.Solid W)
    (h₁ : ∀ p,supVal U p-supVal V p =
      max (min (supVal B p-supVal A p) (k*supVal K p)) (-(k*supVal K p)))
    (h₂ : ∀ p,supVal C p-supVal D p = max (supVal B p-supVal A p-k*supVal K p) 0)
    (h₃ : ∀ p,supVal U p-supVal W p = max (supVal A p-supVal B p-k*supVal K p) 0) :
    let N:=((m+2:ℕ):ℝ)
    let R:=((m+1:ℕ):ℝ)
    BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) ≤
      (M*N*(BBC.M K D C+BBC.M K W U)+remainder N R M k r τ)
      + (N*R*(Real.sqrt (Q K K X)/τ))*Real.sqrt (Q K V U) := by
  intro N R
  have hN : 0<N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  obtain ⟨hx,ι,inst,l,μ,α,b,hf,hu,ha,hb,hJ,hY⟩ := hh
  have hz' := BEH.estimate hk hv hf hx (interior_subset hz) hu ha hb ht.le hm hs
  have hg := BEH.charge hk hf hx hu
  have hd' := (le_abs_self _).trans (BEI.drift hk hv hf hx hu ha hb ht hX)
  have hsmall : ∑ i,μ i*α i*supVal X (l i) ≤ M*N*r := by
    apply le_of_mul_le_mul_left _ ht
    rw [hg]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hd') hN.le]
  have hcost := tail_cost hN hR ht' ht hg hsmall hz'
  have hdiff := BEN.pairing hk hi hv hf hx hu ha hb ht hm (by linarith) hv' hu'
    (r:=k) (fun p hp => by
      rw [h₁,hp,mul_one]
      exact abs_le.mpr ⟨le_max_right ..,max_le (min_le_right ..) (by linarith)⟩)
  dsimp only at hdiff
  have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (BEM.cauchy hk hx hv' hu')) (show 0≤N*R by positivity)) ht.le
  rw [←hJ]
  apply (BEN.clip hk hv hf ha ht' hc hd hu' hw h₁ h₂ h₃).trans
  rw [show (N*R*(Real.sqrt (Q K K X)/τ))*Real.sqrt (Q K V U) =
    N*R*(Real.sqrt (Q K K X)*Real.sqrt (Q K V U))/τ by ring]
  linarith only [hmul,hcost,(abs_le.mp hdiff).1]

end Planar.BER
