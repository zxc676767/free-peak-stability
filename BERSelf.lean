import BERScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BER
open Dimension ND NP NJ OQ OP BEM
variable {m : ℕ} {K A B C D U V W X Y Z : Set (Space (m+2))} {p : Space (m+2)}
  {N R b z a τ M s c k r ε g e q : ℝ}

set_option maxHeartbeats 1000000 in
theorem self_test (hk : PR.Solid K) (hi : 0∈interior K) (hv : volume.real K=1)
    (hh : BEA.Built s c K A B X p ε M τ) (hz : 0∈interior X) (hm : 0≤M)
    (ht : 0<τ) (hs : τ*M≤1/2) (hr : 0≤r) (hX : ∀ p,supVal K p=1 → |supVal X p-1|≤r) :
    let N:=((m+2:ℕ):ℝ)
    let R:=((m+1:ℕ):ℝ)
    0≤gap K X τ ∧ gap K X τ ≤ BEO.value s c K (BEO.field K X) (BDN.artificial K p ε)/τ ∧
    N*R*(Real.sqrt (Q K K X)/τ)^2 ≤ gap K X τ + cost N R M r*(1+gap K X τ) := by
  intro N R
  have hN : 0<N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  obtain ⟨hx,ι,inst,l,μ,α,b,hf,hu,ha,hb,hJ,hY⟩ := hh
  have hz' := BEH.estimate hk hv hf hx (interior_subset hz) hu ha hb ht.le hm hs
  have hg := BEH.charge hk hf hx hu
  have ha' : (∑ i,μ i*α i*supVal X (l i))/τ = gap K X τ := by
    unfold gap
    rw [←hg]
    field_simp; ring
  refine ⟨div_nonneg (mul_nonneg hN.le hz'.nonneg) (sq_nonneg _),
    ha' ▸ div_le_div_of_nonneg_right (hY X) ht.le,?_⟩
  have h₁ := BEN.pairing hk hi hv hf hx hu ha hb ht hm (by linarith) hk hx
    (r:=r) (fun p hp => by rw [hp]; exact hX _ hp)
  dsimp only at h₁
  rw [radial hk hx,sub_zero,←BEM.diagonal hk hx] at h₁
  simp_rw [BEN.unit hk hf,mul_sub,mul_one,Finset.sum_sub_distrib,hb,sub_zero] at h₁
  have h₂ := (div_le_div_of_nonneg_right (abs_le.mp h₁).2 ht.le).trans
    (self_cost (a:=gap K X τ) hN hR hr ht rfl hz')
  rw [sub_div,ha'] at h₂
  rw [div_pow,Real.sq_sqrt (OQ.positive hk hk hx),←mul_div_assoc,pow_two,←div_div]
  exact sub_le_iff_le_add'.mp h₂

end Planar.BER
