import BBYEquality
import ICZPrice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


/-- At the same CDF level the reciprocal cutoff for the contact cut
is strictly larger than the ordinary one. -/
theorem ordered (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    a n s c < depth n s c := by
  have hp := bStar_pos hn hs hc
  have hq := b_pos hs hc
  rw [YH.a,depth,inv_lt_inv₀ (T_pos s hq) (T_pos s hp),(T_strict s).lt_iff_lt]
  apply ((massTo_strict n s).lt_iff_lt hp.le hq.le).mp
  have h := bStar_mass hn hs hc
  rw [massTo,massTo,b_mass hs hc]
  rw [massTo] at h
  linarith only [h,w_pos n s hp]

/-- Even after optimizing over the common depth, requiring both cuts to
have that same depth incurs a strictly positive loss. -/
theorem tied_gap (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ C>0, ∀ r>0, C ≤ excess n s r r := by
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (le_refl (0:ℝ)) zero_le_one zero_le_one
  by_contra! h
  obtain ⟨u,_,hu,hq⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose R hR hr using fun j => h (u j) (hu j)
  have ht : ∀ᶠ j in atTop, 0<R j := Eventually.of_forall hR
  have he := squeeze_zero (fun j => (envelope hn hs hc hb (R j) (hR j)).1)
    (fun j => (hr j).le) hq
  have hd := (near_iff hn hs hc hb ht (R:=R)).mp he
  have hp := (parameters hn hs (-c)).mp hd
  exact (ordered hn hs (YJ.flip hc)).ne (tendsto_nhds_unique hp.1 hp.2)

end Planar.BBY
