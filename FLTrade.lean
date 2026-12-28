import FLTradeUpper

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

def floorAt (n : ℕ) (s ε : ℝ) (P : ℝ → Prop) := sInf {v : ℝ |
  ∃ f : Space n → ℝ, Law s f ∧ P (M f) ∧ TD.dist s f = ε ∧ FP.dist s f = v}

theorem tradeoff (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) {P : ℝ → Prop}
    (hP : ∃ m, 0 < m ∧ P m) :
    Tendsto (fun ε => floorAt n s ε P / ε^(n+1)) (𝓝[>] 0) (𝓝 (trade n s)) := by
  obtain ⟨m,hm,hpm⟩ := hP
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    filter_upwards [self_mem_nhdsWithin,sharp_lower hn hs hb',
      sharp_upper hn hs hm (lt_add_one (trade n s))] with ε he hl hu
    obtain ⟨f,hf,hf',hd,_⟩ := hu
    apply hb.trans_le
    rw [le_div_iff₀ (pow_pos he _)]
    refine le_csInf ⟨_,f,hf,hf'.symm ▸ hpm,hd,rfl⟩ ?_
    rintro _ ⟨g,hg,_,hε,rfl⟩
    exact hl g hg hε.ge
  intro b hb
  filter_upwards [self_mem_nhdsWithin,sharp_upper hn hs hm hb] with ε he hu
  obtain ⟨f,hf,hf',hd,hv⟩ := hu
  apply (div_lt_iff₀ (pow_pos he _)).mpr
  refine lt_of_le_of_lt ?_ hv
  refine csInf_le ⟨0,?_⟩ ⟨f,hf,hf'.symm ▸ hpm,hd,rfl⟩
  rintro _ ⟨g,hg,_,_,rfl⟩
  exact (FP.bounds hg hn hs).1

end Planar.FL

