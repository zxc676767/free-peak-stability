import BERLimit
import BERSelf
import BEYBase
import BEQBridge
import BEAResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BER
open Dimension ND NP NJ OQ OP BEM
variable {m : ℕ} {K A B C D U V W X Y Z : Set (Space (m+2))} {p : Space (m+2)}
  {N R b z a τ M s c k r ε g e q : ℝ}

variable {F : Dir (m+2) → ℝ} {E : ℝ} {S L H P : ℕ → Set (Space (m+2))} {T ρ : ℕ → ℝ}

set_option maxHeartbeats 1500000 in
theorem join (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S L H)
    (hc : c∈Ioo (-1:ℝ) 1)
    (hJ : Tendsto (fun j => BEO.value s c (S j) (BEO.speed (S j) (L j) (H j))
      (BDN.artificial (S j) p (OQ.shrink j))) atTop (𝓝 (IGM.peak s K F p)))
    (hm : 0≤M) (hδ : BEQ.Control s c K p S OQ.shrink T)
    (hb : ∀ j,T j*M≤1/2) (hn : Near K P)
    (hx : ∀ j, 0∈interior (P j) ∧
      BEA.Built s c (S j) (L j) (H j) (P j) p (OQ.shrink j) M (T j)) :
    BEY.Tests s (IGM.peak s K F p) E K p := by
  have hu : ∀ j, PR.Solid (P j) := fun j => (hx j).2.1
  have ht := hδ.1
  have hT := hδ.2.1
  obtain ⟨ρ,hρ,hr⟩ := BEI.uniform hk hi h.coupled.body hu h.coupled.nearA hn
  obtain ⟨t,q,ht',hq,hcut⟩ := limit hk hi hf h hm ht hb hx hr hρ hT
  let N := ((m+2:ℕ):ℝ)
  let R := ((m+1:ℕ):ℝ)
  let a := fun j => gap (S j) (P j) (T j)
  let e := fun j => T j+cost N R M |ρ j|
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,cost,abs_zero,mul_zero,zero_mul,add_zero] using
      hT.add ((((hρ.abs.const_mul 2).mul_const N).mul_const R).mul_const (2+M^2))
  have hj := hr.mono fun j hj => self_test (h.stage j).body (h.coupled.center j)
    (h.stage j).unit (hx j).2 (hx j).1 hm (ht j) (hb j) (abs_nonneg (ρ j))
    (fun l hl => (hj l hl).trans (le_abs_self _))
  have hh := hδ.bridge hk hs hc h (Eventually.of_forall hu) hn
    (D:=T) (a:=a) (Eventually.of_forall fun _ => le_rfl) (hj.mono fun _ h' => h'.2.1)
  refine ⟨S,_,P,_,T,a,e,_,t,q,h.coupled.nearP,h.coupled.limit,h.mass,he,?_,hJ,ht',hq,hcut⟩
  filter_upwards [hh,hj] with j hj hg
  have hle : T j ≤ e j := le_add_of_nonneg_right (by unfold cost N R; positivity)
  refine ⟨ht j,(ht j).le.trans hle,hg.1,h.coupled.solid j,BDN.mem (S j) p (OQ.shrink j),hu j,
    hg.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (ht j).le) (add_nonneg zero_le_one hg.1))),
    hj.1.trans (add_le_add le_rfl hle),?_⟩
  obtain ⟨ι,inst,l,g,b,hf',ha⟩ := hj.2
  exact ⟨ι,inst,l,g,b,hf',ha.trans (add_le_add le_rfl hle)⟩

theorem tests (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S L H) :
    BEY.Tests s (IGM.peak s K F p) E K p := by
  obtain ⟨c,hc,_,hJ,_⟩ := BEP.pair hs hk hi hf h
  obtain ⟨T,hδ,hb⟩ := BEQ.choose_scale hk hi hs hc h.coupled (BEA.cap_pos m s c)
  obtain ⟨P,hn,hx⟩ := BEA.sequence hk hi hs hc h hδ.1 hδ.2.1 hb
  exact join hs hk hi hf h hc hJ (BEA.cap_pos m s c).le hδ hb hn hx

end Planar.BER
