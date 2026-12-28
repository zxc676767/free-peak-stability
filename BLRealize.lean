import BPBase
import BLModel
import PRRealize
import BPArc

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

theorem realize (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k) (h : Arc s F) :
    ∃ f : Space n → ℝ, Law s f ∧ M f = k ∧ ProfileOf f F ∧
      mean f = avg n F ∧ variance f = BP.var n F := by
  obtain ⟨G,hg,he,ht⟩ := normalize hn hs h
  obtain ⟨f,hf,hm,hv⟩ := PR.realize hn hs hk hg he
  have hp : ProfileOf f F := fun t h' => (hv t h').trans (ht t)
  exact ⟨f,hf,hm,hp,moments hf hn hs hp⟩

theorem mu_log (n : ℕ) : Center.mu n 0 = (n:ℝ) := by
  simp [Center.mu,Nat.card_Icc]

theorem sigma_log (n : ℕ) : sigma2 n 0 = (n:ℝ) := by
  simp [sigma2,Nat.card_Icc]

theorem endpoints (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k) :
    (∃ f : Space n → ℝ, Law s f ∧ M f = k ∧ mean f = 0 ∧ variance f = 0) ∧
    (∃ g : Space n → ℝ, Law s g ∧ M g = k ∧ mean g = Center.mu n s ∧
        variance g = sigma2 n s) := by
  obtain ⟨f,hf,h1,_,h2,h3⟩ := realize hn hs hk (constant_arc s zero_lt_one)
  obtain ⟨g,hg,h4,_,h5,_⟩ := realize hn hs hk (T_arc s)
  have e := h5.trans (ref_avg hs)
  refine ⟨⟨f,hf,h1,h2.trans (unit_avg n),h3.trans ?_⟩,
    ⟨g,hg,h4,e,(hg.var_sharp hn hs).2.mpr e⟩⟩
  norm_num [BP.var,unit_avg,BP.unit_moment,Nat.factorial]

end Planar.BL
