import OQQ

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

theorem polynomial_compact (ha : ∀ j, PR.Solid (S j)) (hb : ∀ j, PR.Solid (T j))
    (hδ : ∀ j, 0<δ j) (hs : Samples S T δ) :
    ∃ (φ : ℕ → ℕ) (P : Polynomial ℝ), StrictMono φ ∧ P.natDegree≤m+2 ∧
      Jet (fun j => rescale (δ (φ j)) (path (S (φ j)) (T (φ j)))) P := by
  have hl : Limited (fun j => rescale (δ j) (path (S j) (T j))) (Icc (0:ℝ) 1) := by
    intro t ht
    obtain ⟨M,hM⟩ := hs t ht
    refine ⟨M,fun j => ?_⟩
    rw [rescale_eval,value (ha j) (hb j) ht,abs_div,abs_of_nonneg (sq_nonneg (δ j))]
    exact (div_le_iff₀ (sq_pos_of_pos (hδ j))).mpr (hM j)
  exact extract (Icc_infinite zero_lt_one) hl (fun j => rescale_degree (degree (ha j) (hb j)) (δ j))

/-- Fixed-parameter transfer for arbitrary positive-volume convex bodies.
Neither a common normal fan nor polyhedrality is assumed. -/
theorem transfer (ha : ∀ j, PR.Solid (S j)) (hb : ∀ j, PR.Solid (T j))
    (hδ : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0)) (hs : Samples S T δ)
    {E : ℝ} (hE : ∀ r∈Ioo (0:ℝ) 1, ∀ c<E, ∀ᶠ j in atTop, c≤energy (S j) (T j) (δ j) r)
    (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v)
    (ha' : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (δ j) t-chord (excess (S j) (T j) (δ j)) u v t := by
  by_contra hbad
  choose ψ hψ hfail using frequently_atTop.mp (not_eventually.mp hbad)
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  have hsub : Samples (S ∘ ψ) (T ∘ ψ) (δ ∘ ψ) := by
    intro x hx
    obtain ⟨M,hM⟩ := hs x hx
    exact ⟨M,fun j => hM (ψ j)⟩
  obtain ⟨φ,P,hφ,_,hP⟩ := polynomial_compact (S:=S ∘ ψ) (T:=T ∘ ψ)
    (fun j => ha (ψ j)) (fun j => hb (ψ j)) (fun j => hδ (ψ j)) hsub
  let g := ψ ∘ φ
  have hg := hψ'.comp hφ.tendsto_atTop
  have hc (r) (hr : r∈Ioo (0:ℝ) 1) :
      E≤ -P.derivative.derivative.eval r/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) := by
    have hh := (norm_limit (P:=fun j => path (S (g j)) (T (g j)))
      (δ:=fun j => δ (g j)) (f:=fun _ => r) (t:=r) m (fun j => hδ _) (h₀.comp hg)
        hP tendsto_const_nhds).2.2
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ge_of_tendsto hh ?_
    exact hg.eventually (hE r hr c hc)
  have he (x) (hx : x∈Icc (0:ℝ) 1) : Tendsto
      (fun j => excess (S (g j)) (T (g j)) (δ (g j)) x) atTop (𝓝 (P.eval x)) := by
    refine (hP (fun _ => x) x tendsto_const_nhds).1.congr fun j => ?_
    change (rescale _ (path (S (g j)) (T (g j)))).eval x=_
    rw [rescale_eval,value (ha _) (hb _) hx,excess]
    rfl
  have h₁ := he u ⟨hu,(ht.1.trans ht.2).le.trans hv⟩
  have h₂ := he v ⟨hu.trans (ht.1.trans ht.2).le,hv⟩
  have hch := ((h₁.const_mul (v-t)).add (h₂.const_mul (t-u))).div_const (v-u)
  have ht' := he t ⟨hu.trans ht.1.le,ht.2.le.trans hv⟩
  exact not_le.mpr (ha'.trans_le (exact_lower m hc hu hv ht))
    (le_of_tendsto (ht'.sub hch) (Eventually.of_forall fun j => not_lt.mp (hfail (φ j))))

end Planar.OQ
