import BCWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open YH BAT BAV
variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}

open BCQ

theorem survival (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : p∈K) (hp : PR.Solid P)
    (hF : Facets (NJ.center K p) v h m) (hg : ∀ i, g i=supVal P (v i))
    (hb : ∀ β x, optimal (BCS.plain s v h g m) β x →
      ∃ i, h i=0 ∧ g i<v i x) :
    ∃ ε>0, ∀ f, Realizes s K P p f →
      ∀ᶠ d in 𝓝[>] (0:ℝ), (value (BCS.plain s v h g m)/(2*volume.real K)+ε)*d ≤
        FP.dist s (f d) := by
  have hlt := (premium hn hs (weights hF) v h g).mpr (by
    intro b x hx
    obtain ⟨i,hi,he⟩ := hb b x hx
    refine ⟨i,BCU.positive (OP.center_body hk p).compact hF i,hi,?_⟩
    rw [hi,mul_zero,sub_zero]
    exact sub_neg.mpr he)
  obtain ⟨r,hr,hr'⟩ := exists_between (div_lt_div_of_pos_right hlt (mul_pos two_pos hk.pos))
  refine ⟨_,sub_pos.mpr hr,fun f hf => distance hn hs hk hz hp hF hf _ ?_⟩
  rw [←show g=(fun i => supVal P (v i)) from funext hg]
  rwa [add_sub_cancel]

end Planar.BCW
