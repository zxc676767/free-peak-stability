import BERTail
import BEULast
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BER
open Dimension ND NP NJ OQ OP BEM
variable {m : ℕ} {K A B C D U V W X Y Z : Set (Space (m+2))} {p : Space (m+2)}
  {N R b z a τ M s c k r ε g e q : ℝ}

variable {F : Dir (m+2) → ℝ} {E : ℝ} {S L H P : ℕ → Set (Space (m+2))} {T ρ : ℕ → ℝ}

theorem limit (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S L H)
    (hm : 0≤M) (ht : ∀ j, 0<T j) (hs : ∀ j,T j*M≤1/2)
    (hx : ∀ j, 0∈interior (P j) ∧
      BEA.Built s c (S j) (L j) (H j) (P j) p (OQ.shrink j) M (T j))
    (hr : ∀ᶠ j in atTop, ∀ l,supVal (S j) l=1 → |supVal (P j) l-1|≤ρ j)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0)) :
    let N := ((m+2:ℕ):ℝ)
    let R := ((m+1:ℕ):ℝ)
    let d := fun j => Real.sqrt (Q (S j) (S j) (P j))/T j
    let J := fun j => BEO.value s c (S j) (BEO.speed (S j) (L j) (H j))
      (BDN.artificial (S j) p (OQ.shrink j))
    ∃ t q : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 E) ∧
      ∀ᶠ k in atTop, ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 (t k)) ∧
        Tendsto v atTop (𝓝 (q k)) ∧
        ∀ᶠ j in atTop, J j ≤ u j + (N*R*d j)*Real.sqrt (v j) := by
  intro N R d J
  refine BEU.last hk hi hf h (M*N) (J:=J) (w:=N*R) (d:=d)
    (Eventually.of_forall fun j => by unfold d N R; have := ht j; positivity) ?_
  refine Eventually.of_forall fun k => ⟨fun j => remainder N R M k (ρ j) (T j),?_,?_⟩
  · simpa only [remainder,mul_zero,zero_mul,add_zero] using
      ((hρ.const_mul (2*M*N)).add (hT.mul_const (M^2))).const_mul (2*(k:ℝ)*N*R)
  filter_upwards [hr] with j hj
  intro C D U V W hC hD hU hV hW h₁ h₂ h₃ _ _
  exact tail_test (h.stage j).body (h.coupled.center j) (h.stage j).unit
    (hx j).2 (hx j).1 hm (ht j) (hs j) hj (Nat.cast_nonneg k)
    hC hD hU hV hW h₁ h₂ h₃

end Planar.BER
