import OQDecompose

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

/-- A fixed-body estimate passes to arbitrary varying bodies for bounded
virtual summands. No uniqueness of the limiting support difference off
the surface area measure is needed. -/
theorem Fixed.passage (hx : PR.Solid X) (hz : z∈interior X)
    (hw : Good k f) (h : Fixed X z k f E) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j)
    {F G : ℕ → Set (Space (m+2))} (hZ : PR.Solid Z) (hW : PR.Solid W)
    (hf : ∀ j, PR.Solid (F j)) (hg : ∀ j, PR.Solid (G j)) (hF : Near Z F) (hG : Near W G)
    (he : ∀ j, Diff (S j) (T j) (F j) (G j) (δ j))
    {τ : ℕ → ℝ} (hr : ∀ j, τ j∈Ioo (0:ℝ) 1)
    (hl : Tendsto (fun j => error k (ON.segment (S j) (T j) (τ j))
      (S j) (T j) z (δ j) f) atTop (𝓝 0)) :
    error k X Z W z 1 f=0 ∧ E≤Q X Z W ∧
      Tendsto (fun j => energy (S j) (T j) (δ j) (τ j)) atTop (𝓝 (Q X Z W)) := by
  have hi := fun j => Ioo_subset_Icc_self (hr j)
  have hb := fun j => stable (hs j) (ht j) (hi j)
  have hB := hS.interval hT hx hs ht hi
  have heq : error k X Z W z 1 f=0 := by
    refine tendsto_nhds_unique (loss_limit hx hZ hW hb hf hg hB hF hG hz hw 1) ?_
    exact hl.congr (fun j => convert_error (he j) (hd j))
  refine ⟨heq,?_,(continuous_Q hx hZ hW hb hf hg hB hF hG).congr fun j =>
    identify (hs j) (ht j) (hf j) (hg j) (he j) (hd j) (hr j)⟩
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨ε,hε,hb⟩ := h c hc
  exact hb _ _ hZ hW (heq.trans_lt hε)

theorem Fixed.lsc (hx : PR.Solid X) (hz : z∈interior X)
    (hw : Good k f) (h : Fixed X z k f E) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j)
    (hb : Bounded S T δ) {τ : ℕ → ℝ} (hr : ∀ j, τ j∈Ioo (0:ℝ) 1)
    (hl : Tendsto (fun j => error k (ON.segment (S j) (T j) (τ j))
      (S j) (T j) z (δ j) f) atTop (𝓝 0)) {c : ℝ} (hc : c<E) :
    ∀ᶠ j in atTop, c≤energy (S j) (T j) (δ j) (τ j) := by
  by_contra hbad
  choose q hq hf' using frequently_atTop.mp (not_eventually.mp hbad)
  obtain ⟨φ,Z,W,F,G,hφ,hZ,hW,hf,hg,hF,hG,he⟩ := hb.extract hx q
  let g := q ∘ φ
  have hh : Tendsto g atTop atTop := (tendsto_atTop_mono hq tendsto_id).comp hφ
  obtain ⟨_,hu,hv⟩ := h.passage hx hz hw (S:=S ∘ g) (T:=T ∘ g) (δ:=δ ∘ g) (τ:=τ ∘ g)
    (fun j => hs (g j)) (fun j => ht (g j)) ((show Tendsto _ _ _ from hS).comp hh)
    ((show Tendsto _ _ _ from hT).comp hh) (fun j => hd _) hZ hW hf hg hF hG he
    (fun j => hr _) (hl.comp hh)
  obtain ⟨j,hj⟩ := (hv.eventually_const_lt (hc.trans_le hu)).exists
  exact hf' (φ j) hj.le

end Planar.OQ
