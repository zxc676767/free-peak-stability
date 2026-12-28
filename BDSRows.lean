import BDSDrift
import BDSCone
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Ref XT YH ICZ BCL
variable {N : ℕ} {s c h r t u v d z : ℝ} {f g : ℝ → ℝ}


def gain (N : ℕ) (s c h r X : ℝ) := plus N h (move N s c h r) (r*X)
def loss (N : ℕ) (s c h r X : ℝ) := minus N h (move N s c h r) (r*X)

theorem signed (hn : 1<N) (hs : 0<1+(N:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h r : ℝ) :
    Pay N s (fun X => gain N s c h r X-loss N s c h r X) (drift N s c h r) := by
  let b := move N s c h r
  have he : r*q N s-b-depth h b/N = drift N s c h r := adjusted hn hs hc h r
  rw [←he]
  refine ((((first hn hs).scale r).sub (constant hs b)).sub (constant hs (depth h b/N))).congr ?_
  intro X _
  exact (difference N h b (r*X)).symm

theorem absolute (hn : 1<N) (hs : 0<1+(N:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h r : ℝ) :
    Pay N s (fun X => gain N s c h r X+loss N s c h r X)
      (amount N s c h r - c*drift N s c h r) := by
  rcases le_or_gt 0 r with hr|hr
  · obtain ⟨hp,hd,he⟩ := forward hr N s c h
    have hu := mul_nonneg hr (a_pos hs (YJ.flip hc)).le
    have hv : depth h (r*a N s (-c))=0 := by
      rw [depth,max_eq_right (neg_nonpos.mpr hu),ite_self]
    rw [hp,hd,show r*price N s (-c)-c*(r*(q N s-a N s (-c))) =
      r*(price N s (-c)-(-c)*(a N s (-c)-q N s)) by ring]
    refine ((plain_fee hn hs (YJ.flip hc)).scale r).congr ?_
    intro X _
    dsimp only [gain,loss]
    rw [he,ordinary_sum hv,←mul_sub,abs_mul,abs_of_nonneg hr]
  by_cases hh : h=0
  · subst h
    obtain ⟨hp,hd,he⟩ := touching hr N s c
    rw [hp,hd,mul_left_comm c (-r),←mul_sub]
    refine ((star_fee hn hs hc).scale (-r)).congr ?_
    intro X hx
    dsimp only [gain,loss]
    rw [he,contact_sum hn hr (BBY.depth_pos hn hs hc) hx]
  obtain ⟨hp,hd,he⟩ := inward hr hh N s c
  have hv : depth h (r*a N s c)=0 := by rw [depth,if_neg hh]
  rw [hp,hd,mul_left_comm c (-r),←mul_sub]
  refine ((plain_fee hn hs hc).scale (-r)).congr ?_
  intro X _
  dsimp only [gain,loss]
  rw [he,ordinary_sum hv,←mul_sub,abs_mul,abs_of_neg hr]

end Planar.BDS
