import OQFixed

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

/-- A single moving radial comparison suffices for every interior
parameter of every volume chord when the virtual summands are bounded.
No a priori upper bound on the deficit and no smallness assumption on
the scalar step are required. -/
theorem Fixed.sharp (hx : PR.Solid X) (hz : z∈interior X)
    (hw : Good k f) (h : Fixed X z k f E) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j)
    (hb : Bounded S T δ) {τ : ℕ → ℝ} (hr : ∀ j, τ j∈Ioo (0:ℝ) 1)
    (hl : Tendsto (fun j => error k (ON.segment (S j) (T j) (τ j))
      (S j) (T j) z (δ j) f) atTop (𝓝 0))
    (h₁ : ∀ j, volume.real (S j)=1) (h₂ : ∀ j, volume.real (T j)=1)
    (hi : t∈Ioo (0:ℝ) 1)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (δ j) t := by
  by_contra hbad
  choose q hq hf' using frequently_atTop.mp (not_eventually.mp hbad)
  obtain ⟨φ,Z,W,F,G,hφ,hZ,hW,hf,hg,hF,hG,he⟩ := hb.extract hx q
  let g := q ∘ φ
  have hh : Tendsto g atTop atTop := (tendsto_atTop_mono hq tendsto_id).comp hφ
  have hu : Near X (S ∘ g) := (show Tendsto _ _ _ from hS).comp hh
  have hv : Near X (T ∘ g) := (show Tendsto _ _ _ from hT).comp hh
  obtain ⟨_,hQ,_⟩ := h.passage hx hz hw (S:=S ∘ g) (T:=T ∘ g) (δ:=δ ∘ g) (τ:=τ ∘ g)
    (fun j => hs (g j)) (fun j => ht (g j)) hu hv (fun j => hd _) hZ hW hf hg hF hG he
    (fun j => hr _) (hl.comp hh)
  obtain ⟨_,_,hlim⟩ := exact_limit (S:=S ∘ g) (T:=T ∘ g) (δ:=δ ∘ g) hx hZ hW
    (fun j => hs (g j)) (fun j => ht (g j)) hf hg hu hv hF hG (fun j => hd _) he
    (fun j => h₁ _) (fun j => h₂ _)
  have ht₁ := hi.1
  have ht₂ := sub_pos.mpr hi.2
  obtain ⟨j,hj⟩ := ((hlim t hi).eventually_const_lt
    (ha.trans_le (mul_le_mul_of_nonneg_left hQ (by positivity)))).exists
  exact hf' (φ j) hj

end Planar.OQ
