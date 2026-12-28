import OQSelect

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

/-- Only one interpolation parameter and one prescribed sequence of
steps are used. The polytope pair is free at each index. -/
def Single (X : Set (Space (m+2))) (z : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (t : ℝ) (δ : ℕ → ℝ) (E : ℝ) :=
  ∀ c<E, ∃ ε>0, ∀ᶠ j in atTop, ∀ A B : Set (Space (m+2)), ∀ G : Data A B,
    z∈interior (ON.segment A B t) → hausdorffDist X A<ε → hausdorffDist X B<ε →
    error k (ON.segment A B t) A B z (δ j) f<ε → c≤G.energy (δ j) t

theorem Single.general (hx : PR.Solid X) (hw : Good k f) (ht : t∈Ioo (0:ℝ) 1)
    (h : Single X z k f t δ E) {c : ℝ} (hc : c<E) :
    ∃ ε>0, ∀ᶠ j in atTop, ∀ A B : Set (Space (m+2)), PR.Solid A → PR.Solid B →
      z∈interior (ON.segment A B t) → hausdorffDist X A<ε → hausdorffDist X B<ε →
      error k (ON.segment A B t) A B z (δ j) f<ε → c≤energy A B (δ j) t := by
  obtain ⟨ε,he,hb⟩ := h c hc
  refine ⟨ε,he,?_⟩
  filter_upwards [hb] with i hbi
  intro A B ha hb' hz hA hB hl
  obtain ⟨U,hu,hU⟩ := sequence ha
  obtain ⟨V,hv,hV⟩ := sequence hb'
  have h₁ := fun j => (hu j).1
  have h₂ := fun j => (hv j).1
  have ht' := Ioo_subset_Icc_self ht
  have hm := hU.mix hV ha hb' h₁ h₂ ht'
  have hu' := stable ha hb' ht'
  have hv' := fun j => stable (h₁ j) (h₂ j) ht'
  have hi := centers hu' hz hv' hm
  have hh := loss_limit hu' ha hb' hv' h₁ h₂ hm hU hV hz hw (δ i)
  refine ge_of_tendsto (along ha hb' h₁ h₂ hU hV (δ i) ht') ?_
  filter_upwards [hi,hU.move ha hx hA,hV.move hb' hx hB,hh.eventually_lt_const hl] with j hj h₃ h₄ h₅
  obtain ⟨G⟩ := data_exists (h₁ j) (h₂ j) (hu j).2.1 (hv j).2.1
  rw [←data_energy G _ ht]
  exact hbi _ _ G hj h₃ h₄ h₅

theorem single_iff (hx : PR.Solid X) (hw : Good k f) (ht : t∈Ioo (0:ℝ) 1)
    (hδ : ∀ j, δ j∈Ioo (0:ℝ) 1) (h₀ : Tendsto δ atTop (𝓝 0)) :
    Single X z k f t δ E ↔ Moving X z k f E := by
  constructor
  · intro h c hc
    obtain ⟨ε,he,hb⟩ := h.general hx hw ht hc
    refine ⟨ε,he,?_⟩
    intro Y Z W hy hZ hW hz hd hl
    have hi := fun j => Ioo_subset_Icc_self (hδ j)
    let U := fun j => ON.segment Y Z (δ j)
    let V := fun j => ON.segment Y W (δ j)
    have hu (j) : PR.Solid (U j) := stable hy hZ (hi j)
    have hv (j) : PR.Solid (V j) := stable hy hW (hi j)
    have hU : Near Y U := collapse hy hZ hi h₀
    have hV : Near Y V := collapse hy hW hi h₀
    have hi' := Ioo_subset_Icc_self ht
    have hm := hU.same hV hy hu hv hi'
    have hk := fun j => stable (hu j) (hv j) hi'
    have hℓ := loss_limit hy hZ hW hk (fun _ => hZ) (fun _ => hW) hm (constant_near _)
      (constant_near _) hz hw 1
    have hs (j) : Diff (U j) (V j) Z W (δ j) := by
      intro p
      unfold U V
      rw [support hy hW (hi j),support hy hZ (hi j)]
      ring
    refine ge_of_tendsto (energy_limit hy hu hv hU hV hZ hW (fun _ => hZ) (fun _ => hW)
      (constant_near _) (constant_near _) (fun j => (hδ j).1) hs ht) ?_
    filter_upwards [hb,centers hy hz hk hm,hU.move hy hx hd,hV.move hy hx hd,
      hℓ.eventually_lt_const hl] with j hj hz' h₁ h₂ h₃
    refine hj _ _ (hu j) (hv j) hz' h₁ h₂ ?_
    rw [convert_error (hs j) (hδ j).1]
    exact h₃
  intro h c hc
  obtain ⟨ε,hε,hb⟩ := h.bound hx hc
  refine ⟨ε,hε,Eventually.of_forall fun j A B G hz hA hB hl => ?_⟩
  rw [data_energy G _ ht]
  exact hb A B G.H.left G.H.right _ (hδ j).1 _ ht hz hA hB hl

end Planar.OQ
