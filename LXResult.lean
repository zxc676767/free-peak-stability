import LXCriterion
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

open LB

/-- The same optimal quantile and coefficient control all mixed-area
tests on a single extraction and the unconditional trapezoid lower
bound for the actual free-peak modulus. -/
theorem planar (hs : 0<1+2*s) :
    ∃ U W a, QData s U W ∧ Peak U W a ∧ (∀ b, Peak U W b → b=a) ∧
    (1+2*s)/2 * FG.objective U W a ≤
      liminf (fun ε => FP.modulus 2 s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) ∧
    ∀ u v, Roots 2 s u v → ∀ F : ℕ → Space 2 → ℝ, Tendsto F atTop (near 2 s) →
      ∃ (φ : ℕ → ℕ) (Z : ℕ → Space 2) (m : ℕ → Map₂) (K : Set (Space 2)),
      StrictMono φ ∧ (∀ i, MeasurePreserving (m i) volume volume) ∧
      PR.Solid K ∧ 0∈K ∧ volume.real K = 1 ∧
      Tendsto (fun i => hausdorffDist K (Dlevel s u v (F ∘ φ) Z m v i)) atTop (𝓝 0) ∧
      ∀ P J c, Test K P J U W c →
        let E := Eval s u v (F ∘ φ) Z m (fun _ => P)
        let M := FG.objective U W a
        limsup (fun i => (E i : EReal)) atTop ≤ (M : EReal) ∧
        (Tendsto E atTop (𝓝 M) ↔ c=a ∧ volume.real P=max 0 (U c^2-W (-c)*U (-c)) ∧
         ∀ Q, Part K Q → Tendsto (fun i => oriented s u v (F ∘ φ) Z m P i Q)
           atTop (𝓝 (cross K P Q / M))) := by
  obtain ⟨U,W,hu,a,ha,hh⟩ := QData_exists hs
  refine ⟨U,W,a,hu,ha,hh,(hu.trapezoid hs ha.1).1,?_⟩
  intro u v h F hf
  obtain ⟨φ,Z,m,K,hφ,hm,hk,h₀,hv,he,h₁,_⟩ := LH.extract (by norm_num;exact hs) h hf
  refine ⟨φ,Z,m,K,hφ,hm,hk,h₀,hv,he,?_⟩
  intro P J c ht E M
  have hb := body hk
  refine ⟨?_,criterion hs h (hf.comp hφ.tendsto_atTop) (Eventually.of_forall hm)
    hb he hu ha hh ht⟩
  obtain ⟨hp,hl,_⟩ := ht.control hs hu hb hv
  obtain ⟨R,hr,hq⟩ := hp.test hb
  exact (h₁ P R ht.left hr hq).trans (EReal.coe_le_coe_iff.mpr
    (hl.trans (ha.2.2 (Ioo_subset_Icc_self ht.inside))))

end Planar.LX
