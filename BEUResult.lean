import BETResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEU
open Dimension ND NP NJ OP BET
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

/-- The two scalar limits in the fixed-cutoff test. The first sequence
may be perturbed by any error tending to zero at each fixed cutoff. -/
theorem tests (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B)
    (M : ℝ) :
    ∃ t q : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 E) ∧
    ∀ᶠ k in atTop, ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 (t k)) ∧
      Tendsto v atTop (𝓝 (q k)) ∧
      ∀ j, ∃ C D U V W : Set (Space (m+2)),
        PR.Solid C ∧ PR.Solid D ∧ PR.Solid U ∧ PR.Solid V ∧ PR.Solid W ∧
        (∀ p, supVal U p-supVal V p =
          max (min (supVal (B j) p-supVal (A j) p) (k*supVal (S j) p)) (-(k*supVal (S j) p))) ∧
        (∀ p, supVal C p-supVal D p =
          max (supVal (B j) p-supVal (A j) p-k*supVal (S j) p) 0) ∧
        (∀ p, supVal U p-supVal W p =
          max (supVal (A j) p-supVal (B j) p-k*supVal (S j) p) 0) ∧
        0≤BBC.M (S j) D C ∧ 0≤BBC.M (S j) W U ∧
        M*(BBC.M (S j) D C + BBC.M (S j) W U) = u j ∧
        OQ.Q (S j) V U ≤ v j := by
  refine ⟨fun k => M*tail K F k,fun k => upper K F E k,?_,?_,?_⟩
  · simpa only [mul_zero,Function.comp_def] using
      ((tail_zero hk hi hf).comp tendsto_natCast_atTop_atTop).const_mul M
  · exact (upper_zero hk hi hf E).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk'
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk'
  refine ⟨_,_,(tail_limit hk hi hf h hkp.le).const_mul M,upper_limit hk hi hf h hkp.le,?_⟩
  intro j
  obtain ⟨C,D,U,V,W,hc,hd,hu,hv,hw,hf',hp,hn,h₁,h₂,he,hq⟩ :=
    BET.clip (h.stage j) (h.coupled.center j) hkp
  exact ⟨C,D,U,V,W,hc,hd,hu,hv,hw,hf',hp,hn,h₁,h₂,congrArg (M*·) he,hq⟩

end Planar.BEU
