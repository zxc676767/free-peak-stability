import BCQSwap
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


def value {N : ℕ} (f : ℝ → ℝ → Space N → ℝ) := sInf (BBX.levels N f)
def best {N : ℕ} (f : ℝ → ℝ → Space N → ℝ) (c : ℝ) := ⨅ b, ⨅ x, f c b x
def optimal {N : ℕ} (f : ℝ → ℝ → Space N → ℝ) (b : ℝ) (x : Space N) :=
  ∀ c∈Ioo (-1:ℝ) 1, f c b x ≤ value f

def Solved {N : ℕ} (f : ℝ → ℝ → Space N → ℝ) :=
  IsLeast (BBX.levels N f) (value f) ∧ ∃ c∈Ioo (-1:ℝ) 1, ∀ b x, value f ≤ f c b x

theorem solve (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (f : ℝ → ℝ → Space (n+1) → ℝ)
    (he : ∀ c b x, f c b x = game n s k m c (g-shift l h b x))
    (hmn : ∀ c∈Ioo (-1:ℝ) 1, ∃ b x, f c b x=best f c)
    (hlo : ∀ c∈Ioo (-1:ℝ) 1, ∀ b x, best f c ≤ f c b x)
    (hmax : ∃ c∈Ioo (-1:ℝ) 1, ∀ t∈Ioo (-1:ℝ) 1, best f t ≤ best f c) :
    Solved f := by
  obtain ⟨c,hc,ht⟩ := hmax
  have H : IsLeast (BBX.levels (n+1) f) (best f c) := by
    constructor
    · apply (swap hn hs hm f he).mpr
      intro t hh
      obtain ⟨b,u,hu⟩ := hmn t hh
      exact ⟨b,u,hu.trans_le (ht t hh)⟩
    rintro _ ⟨b,u,hu⟩
    exact (hlo c hc b u).trans (hu c hc)
  rw [Solved,value,H.csInf_eq]
  exact ⟨H,c,hc,hlo c hc⟩

end Planar.BCQ
