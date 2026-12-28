import MTEntropy
import BLIdentify

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

theorem radius_same (hf : Law s f) (hg : Law s g) (hn : 0 < n) :
    EqOn (radius s f) (radius s g) (interval s) ↔ BL.Same f g := by
  constructor
  · intro he y hy
    have e := congrArg (fun r : ℝ => r^n) (he (T_mem s hy))
    simpa only [radius_power hf hn,radius_power hg hn,K_T] using e
  intro he t ht
  have hh : radius s f t ^ n = radius s g t ^ n := by
    obtain ⟨y,hy,rfl⟩ := BP.reach ht.1 ht.2
    rw [radius_power hf hn,radius_power hg hn,K_T,K_T]
    exact he _ hy
  exact (pow_left_inj₀ ((law_adm hf hn).nn _ ht) ((law_adm hg hn).nn _ ht) hn.ne').mp hh

theorem entropy_law (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) {u : Space n → ℝ} (hu : u ∈ family s f q k)
    (hsp : ∃ j b, Spline (interval s) (radius s u) j b ∧ j ≤ k+1)
    (hg : g ∈ family s f q k) :
    entropy g (q k) = entropy u (q k) ↔ BL.infoLaw g = BL.infoLaw u :=
  (entropy_eq_iff hf hn hs hq hu hsp hg).trans
    ((radius_same hg.1 hu.1 hn).trans (BL.same_law hg.1 hu.1))

end Planar.MT
