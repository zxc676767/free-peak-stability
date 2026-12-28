import BPBase
import BLOrder
import BLRealize
import BPPath
import BPMatch

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def Region (n : ℕ) (s k m : ℝ) :=
  {v : ℝ | ∃ f : Space n → ℝ, Law s f ∧ M f = k ∧ mean f = m ∧ variance f = v}

/-- The complete fixed-peak region. Both comparisons also apply to competitors
with a different peak. Each of the four comparisons includes the equivalence
for every integrable strictly convex test. -/
theorem extremal (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k)
    (ha : 0 < a) (hc : 0 < c) (ha' : avg n (BP.low s a) = m)
    (hc' : avg n (high s c) = m) :
    ∃ l u : Space n → ℝ,
      (Law s l ∧ M l = k ∧ ProfileOf l (BP.low s a) ∧ mean l = m ∧
        variance l = BP.var n (BP.low s a)) ∧
      (Law s u ∧ M u = k ∧ ProfileOf u (high s c) ∧ mean u = m ∧
        variance u = BP.var n (high s c)) ∧
      (∀ f, Law s f → mean f = m →
        Comparison l f (ProfileOf f (BP.low s a)) ∧ Comparison f u (ProfileOf f (high s c))) ∧
      Region n s k m = Icc (variance l) (variance u) := by
  obtain ⟨l,hl,hlk,hlp,hlm,hlv⟩ := realize hn hs hk (low_arc s ha)
  obtain ⟨u,hu,huk,hup,hum,huv⟩ := realize hn hs hk (high_arc s hc.le)
  have el := hlm.trans ha'
  have eu := hum.trans hc'
  have ho (f : Space n → ℝ) (hf : Law s f) (he : mean f = m) :=
    And.intro (lower hl hf hn hs ha hlp (el.trans he.symm))
      (upper hf hu hn hs hc hup (he.trans eu.symm))
  refine ⟨l,u,⟨hl,hlk,hlp,el,hlv⟩,⟨hu,huk,hup,eu,huv⟩,ho,?_⟩
  ext v
  constructor
  · rintro ⟨f,hf,_,he,rfl⟩
    exact ⟨(ho f hf he).1.le,(ho f hf he).2.le⟩
  intro hv
  rw [hlv,huv] at hv
  obtain ⟨F,hF,hm,hv⟩ := intermediate hn hs ha hc ha' hc' hv
  obtain ⟨f,hf,hk',_,h1,h2⟩ := realize hn hs hk hF
  exact ⟨f,hf,hk',h1.trans hm,h2.trans hv⟩

theorem boundaries (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k)
    (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃ a c, (0 < a ∧ s*a < 1 ∧ avg n (BP.low s a) = m) ∧
      (0 < c ∧ avg n (high s c) = m) ∧
      Region n s k m = Icc (BP.var n (BP.low s a)) (BP.var n (high s c)) ∧
      ∀ f : Space n → ℝ, Law s f → mean f = m →
        (variance f = BP.var n (BP.low s a) ↔ ProfileOf f (BP.low s a)) ∧
        (variance f = BP.var n (high s c) ↔ ProfileOf f (high s c)) := by
  obtain ⟨a,⟨⟨ha,hb⟩,hx⟩,_⟩ := low_match hn hs hm
  obtain ⟨c,⟨hc,hy⟩,_⟩ := high_match hn hs hm
  obtain ⟨l,u,⟨_,_,_,_,hl⟩,⟨_,_,_,_,hu⟩,ho,hr⟩ :=
    extremal hn hs hk ha hc hx hy
  refine ⟨a,c,⟨ha,hb,hx⟩,⟨hc,hy⟩,by rwa [hl,hu] at hr,?_⟩
  intro f hf he
  rw [← hl,← hu,eq_comm (a:=variance f) (b:=variance l)]
  exact ⟨(ho f hf he).1.eq,(ho f hf he).2.eq⟩

end Planar.BL
