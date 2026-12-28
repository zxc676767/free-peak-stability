import NSFinite
import NQEquality
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def Clears (s u v a : ℝ) (A B : Set (Space n)) (b : ℝ) :=
  ∀ (p : Space n) (C : Set (Space n)), PR.Solid C → 0∈C → NT.poly C →
    b ≤ NL.geomCost s u v a A B C p

theorem clearing (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ L>0, ∃ ρ>0, ∀ f : Space n → ℝ, Law s f → V.errorV s f < ρ →
      ∀ b : ℝ, (b + L*V.errorV s f ≤ FP.dist s f →
        Clears s u v (M f) (level f u) (level f v) b) ∧
      (Clears s u v (M f) (level f u) (level f v) b →
        b - L*V.errorV s f ≤ FP.dist s f) := by
  obtain ⟨L,hL,ρ,hρ,hb⟩ := local_bound hn hs h
  refine ⟨L,hL,ρ,hρ,?_⟩
  intro f hf he b
  have aux (p : Space n) (C : Set (Space n)) (hc : PR.Solid C) (h₀ : 0∈C) :
      |geomCost s u v (M f) (level f u) (level f v) C p - BL.tv f (NT.model s C p)|
        ≤ L * V.errorV s f := by
    rw [geomCost_eq hs hf.M_eq.1 hc h₀]
    exact (hb f hf he).2 _ (NT.model_law hn hs hc h₀ p).1
  constructor
  · intro hd p C hc h₀ _
    obtain ⟨hg,_,hm⟩ := NT.model_law hn hs hc h₀ p
    linarith only [hd,FP.upper (f:=f) hg hm,(abs_le.mp (aux p C hc h₀)).1]
  · intro ht
    rw [NT.restrict_gauges hn hs hf]
    obtain ⟨p,C,_,hc,h₀,_⟩ := TD.attained hf hn hs
    obtain ⟨U,hu,_⟩ := NT.poly_model_approx hn hs hc h₀ p
    refine le_csInf ⟨_,p,U 0,(hu 0).1,(hu 0).2.1,(hu 0).2.2,rfl⟩ ?_
    rintro _ ⟨q,D,hd,hz,hP,rfl⟩
    change _ ≤ BL.tv f (NT.model s D q)
    linarith only [(abs_le.mp (aux q D hd hz)).2,ht q D hd hz hP]

variable {F : ℕ → Space n → ℝ} {ε : ℕ → ℝ}

theorem uniform_criterion (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j) :
    let c := ceiling n s u v
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) atTop (𝓝 c) ↔
      ∀ b<c, ∀ᶠ j in atTop,
        Clears s u v (M (F j)) (level (F j) u) (level (F j) v) (b*Real.sqrt (ε j)) := by
  let c := ceiling n s u v
  have hn' : 0<n := by omega
  obtain ⟨L,hL,ρ,hρ,hb'⟩ := clearing hn' hs h
  have he : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hε⟩
  have hL' := ht.sqrt.const_mul L
  rw [Real.sqrt_zero,mul_zero] at hL'
  have aux (x y : ℝ) (hxy : x<y) : ∀ᶠ j in atTop,
      x*Real.sqrt (ε j) + L * V.errorV s (F j) < y*Real.sqrt (ε j) := by
    filter_upwards [hL'.eventually (eventually_lt_nhds (sub_pos.mpr hxy))] with j hj
    have h₁ := mul_lt_mul_of_pos_right hj (Real.sqrt_pos.mpr (hε j))
    rw [mul_assoc,Real.mul_self_sqrt (hε j).le] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left (hb j) hL.le]

  constructor
  · intro hd b hy
    obtain ⟨x,hx,hx'⟩ := exists_between hy
    filter_upwards [aux b x hx, hd.eventually (lt_mem_nhds hx'),
      ht.eventually (eventually_lt_nhds hρ)] with j hj hj' hr
    exact (hb' _ (hf j) ((hb j).trans_lt hr) _).1
      (hj.trans ((lt_div_iff₀ (Real.sqrt_pos.mpr (hε j))).mp hj')).le
  intro hm
  apply tendsto_order.mpr
  constructor
  · intro b hy
    obtain ⟨x,hx,hx'⟩ := exists_between hy
    filter_upwards [aux b x hx,hm x hx',ht.eventually (eventually_lt_nhds hρ)] with j hj hj' hr
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr (hε j))).mpr
    exact (lt_sub_iff_add_lt.mpr hj).trans_le ((hb' _ (hf j) ((hb j).trans_lt hr) _).2 hj')
  intro b hy
  have hu := (NC.bounds hn hs h).2.2.2.1
  filter_upwards [he.eventually (hu b hy)] with j hj
  have h₁ : FP.dist s (F j) ≤ FP.modulus n s (ε j) := by
    refine le_csSup ?_ ⟨F j,hf j,hb j,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact JGTV.dist_le_one hg hn' hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg _)) hj
end Planar.NS
