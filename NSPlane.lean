import NSWitness
import LCResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def Bound (n : ℕ) (s c : ℝ) := ∀ b>c, ∃ ρ>0, ∀ K : ℝ → Set (Space n),
  Flow K → NR.Planes K → energy s K ∈ Ioo 0 ρ → fit s K (b*Real.sqrt (energy s K))

theorem planar (hs : 0<1+2*s) (h : Roots 2 s u v) :
    ∃ F L c, LB.QData s F L ∧ c∈Ioo (-1:ℝ) 1 ∧
      IsMaxOn (FG.objective F L) (Icc (-1:ℝ) 1) c ∧
      let a := (1+2*s)/2 * FG.objective F L c
      0<a ∧ a ≤ NC.floor 2 s u v ∧
      (Tendsto (normalized (FP.modulus 2 s)) (𝓝[>] (0:ℝ)) (𝓝 a) ↔ Bound 2 s a) := by
  obtain ⟨F,L,hQ,c,⟨hc,hp,hm⟩,_⟩ := LB.QData_exists hs
  let a := (1+2*s)/2 * FG.objective F L c
  have ha : 0<a := mul_pos (by positivity) hp
  have hs' : 0<1+((2:ℕ):ℝ)*s := by norm_num; exact hs
  have hn : 2≤(2:ℕ) := le_rfl
  obtain ⟨_,hle,_,_,_,hb⟩ := NC.bounds hn hs' h
  have hl : a ≤ NC.floor 2 s u v := by
    refine hb a ?_
    obtain ⟨w,_,hw⟩ := (hQ.trapezoid hs hc).2
    intro b hba
    filter_upwards [hw b hba] with ε he
    have hd : FP.dist s (LB.lawFn s w (LB.chooseγ s w ε)) ≤ FP.modulus 2 s ε := by
      refine le_csSup ?_ ⟨_,he.1,he.2.1.le,rfl⟩
      refine ⟨1,?_⟩
      rintro _ ⟨g,hg,_,rfl⟩
      exact JGTV.dist_le_one hg (by decide) hs'
    exact he.2.2.trans_le (div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _))
  refine ⟨F,L,c,hQ,hc,hm,ha,hl,?_⟩
  change _ ↔ Bound 2 s a
  rw [convergence_iff hn hs' h]
  exact ⟨fun hx => (upper_iff hn hs' h ha).mp hx.2.le,
    fun hx => by
      have hz := (upper_iff hn hs' h ha).mpr hx
      exact ⟨le_antisymm (hle.trans hz) hl,le_antisymm hz (hl.trans hle)⟩⟩
end Planar.NS
