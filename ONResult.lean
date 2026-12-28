import ONSecant

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

variable {E : ℝ}

/-- A lower bound at each fixed interior parameter suffices. Uniformity
in the parameter is not required. The output applies to the entire
sequence, not just a chosen polynomial limit. -/
theorem transfer (G : ∀ j, Data (U j) (V j)) (hδ : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0)) (hs : Samples U V δ)
    (hE : ∀ r∈Ioo (0:ℝ) 1, ∀ c<E, ∀ᶠ j in atTop, c≤(G j).energy (δ j) r)
    (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*E) :
    ∀ᶠ j in atTop, a<excess (U j) (V j) (δ j) t-chord (excess (U j) (V j) (δ j)) u v t := by
  by_contra hbad
  choose ψ hψ hfail using frequently_atTop.mp (not_eventually.mp hbad)
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  have hsub : Samples (U ∘ ψ) (V ∘ ψ) (δ ∘ ψ) := by
    intro x hx
    obtain ⟨M,hM⟩ := hs x hx
    exact ⟨M,fun j => hM (ψ j)⟩
  obtain ⟨φ,P,hφ,_,hP,hlim⟩ := compact (U:=U ∘ ψ) (V:=V ∘ ψ)
    (fun j => G (ψ j)) (fun j => hδ (ψ j)) (h₀.comp hψ') hsub
  have hc (r) (hr : r∈Ioo (0:ℝ) 1) :
      E≤ -P.derivative.derivative.eval r/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) := by
    have hh := (hlim (fun _ => r) r tendsto_const_nhds (Eventually.of_forall fun _ => hr)).2.2
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ge_of_tendsto hh ?_
    exact (hψ'.comp hφ.tendsto_atTop).eventually (hE r hr c hc)
  let g := ψ ∘ φ
  have ht' := (hlim (fun _ => t) t tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨hu.trans_lt ht.1,ht.2.trans_le hv⟩)).1
  have h₁ : u∈Icc (0:ℝ) 1 := ⟨hu,(ht.1.trans ht.2).le.trans hv⟩
  have h₂ : v∈Icc (0:ℝ) 1 := ⟨hu.trans (ht.1.trans ht.2).le,hv⟩
  have hch := chord_limit (U:=U ∘ g) (V:=V ∘ g) (δ:=δ ∘ g) (G:=fun j => G (g j)) hP h₁ h₂ t
  exact not_le.mpr (ha.trans_le (exact_lower m hc hu hv ht))
    (le_of_tendsto (ht'.sub hch) (Eventually.of_forall fun j => not_lt.mp (hfail (φ j))))

end Planar.ON
