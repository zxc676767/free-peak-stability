import MSChain
import MTCommon

/-! Remove the final sign block of a maximal chain. The cut is the
supremum of the points of opposite sign. Openness keeps both witnesses
strictly away from the cut, including in the presence of zero intervals. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def MaxChain (I : Set ℝ) (D : ℝ → ℝ) (m : ℕ) (b : Bool) (x : ℝ) :=
  Chain I D m b x ∧ ∀ {d y}, ¬ Chain I D (m+1) d y

theorem sign_open (h : Dom I) (hc : ContinuousOn D I) (b : Bool) :
    IsOpen {x | x ∈ I ∧ lit D b x} := by
  cases b
  · exact hc.isOpen_inter_preimage h.isOpen (isOpen_Iio (a:=0))
  exact hc.isOpen_inter_preimage h.isOpen (isOpen_Ioi (a:=0))

theorem MaxChain.tail (h : MaxChain I D m b x) (hy : y ∈ I) (hs : lit D (!b) y) :
    y < x := by
  rcases lt_trichotomy y x with h'|rfl|h'
  · exact h'
  · exact (h.1.sign.not hs).elim
  exact (h.2 (h.1.add hy h' hs)).elim

theorem MaxChain.peel (h : MaxChain I D (m+1) b x) (hd : Dom I) (hc : ContinuousOn D I) :
    ∃ t y, t ∈ I ∧ t < x ∧ Dom (I ∩ Iio t) ∧
      MaxChain (I ∩ Iio t) D m (!b) y ∧
      ∀ z ∈ I, lit D (!b) z → z < t := by
  let A := {z | z ∈ I ∧ lit D (!b) z}
  let t := sSup A
  obtain ⟨y,_,hy⟩ := h.1.2.2
  have ha : A.Nonempty := ⟨y,hy.mem,hy.sign⟩
  have hb : BddAbove A := ⟨x,fun _ hz => (h.tail hz.1 hz.2).le⟩
  have hl (z) (hz : z ∈ A) : z < t := by
    have hp : ∀ᶠ u in 𝓝[>] z, u ∈ A := mem_nhdsWithin_of_mem_nhds
      ((sign_open hd hc (!b)).mem_nhds hz)
    obtain ⟨u,hu,hzu⟩ := (hp.and self_mem_nhdsWithin).exists
    exact (show z < u from hzu).trans_le (le_csSup hb hu)
  have hyt := hl y ⟨hy.mem,hy.sign⟩
  have htx : t < x := by
    have hl' : t ≤ x := csSup_le ha (fun _ hz => (h.tail hz.1 hz.2).le)
    refine lt_of_le_of_ne hl' ?_
    have hcl : closure A ⊆ {x | x ∈ I ∧ lit D b x}ᶜ := closure_minimal
      (fun _ hz hv => hv.2.not hz.2) (sign_open hd hc b).isClosed_compl
    intro he
    have hm : x ∈ closure A := he ▸ (show t ∈ closure A from csSup_mem_closure ha hb)
    exact hcl hm ⟨h.1.mem,h.1.sign⟩
  have ht := hd.lower h.1.mem ((hd.pos _ hy.mem).trans hyt) htx.le
  have hd' : Dom (I ∩ Iio t) := by
    refine ⟨⟨y,hy.mem,hyt⟩,fun _ hv => hd.pos _ hv.1,?_,hd.isOpen.inter isOpen_Iio⟩
    intro v u hu hv hvu
    exact ⟨hd.lower hu.1 hv hvu,hvu.trans_lt hu.2⟩
  refine ⟨t,y,ht,htx,hd',⟨hy.cut hyt,?_⟩,fun z hz hs => hl z ⟨hz,hs⟩⟩
  intro d z hz
  have hzt : z < t := hz.mem.2
  have hz' : Chain I D (m+1) d z := hz.mono inter_subset_left
  by_cases he : d = b
  · subst d
    obtain ⟨v,hv,hzv⟩ := exists_lt_of_lt_csSup ha hzt
    exact h.2 (hz'.add hv.1 hzv hv.2)
  have hbd : (!d) = b := by cases d <;> cases b <;> first | rfl | exact (he rfl).elim
  exact h.2 (hz'.add h.1.mem (hzt.trans htx) (hbd.symm ▸ h.1.sign))

end Planar.MT
