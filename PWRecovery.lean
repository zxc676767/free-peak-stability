import PWResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}

open NP NJ LD LY LU OD
variable {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {hk : PR.Solid X} {hz : z∈interior X}


/-- Each subsequence of an asymptotically maximizing sequence has a
further subsequence along which real gauges realize the geometric
infimum, with a first-order error tending to zero compared to the
unrestricted optimum. -/
theorem recovery (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (hf : ∀ j, Law s (F j)) (he : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j)
    (hf' : Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1))
    {p : ℕ → ℕ} (hp' : StrictMono p) :
    ∃ (k : ℕ → ℕ) (m : ℕ → planeMap) (o w : ℕ → Space 2) (X : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧
      let H := F ∘ p ∘ k
      OC.Limit s u v H m o w X U ∧
      ∃ (hk : PR.Solid X) (z : Space 2) (hz : z∈interior X),
        ∃ x∈(prof hk hz).body,
          let D := PE.scores hk hz s u v U x
          sInf D = OK.sharp s B L c ∧
          ∃ (G : ℕ → Space 2 → ℝ) (r V : ℕ → ℝ),
            (∀ᶠ j in atTop, Law s (G j) ∧ BL.mean (G j)=Center.mu 2 s ∧
              M (G j)=M (H j)*Real.exp (clockShift s u v H (r j) j) ∧ V j∈D) ∧
            Tendsto V atTop (𝓝 (sInf D)) ∧
            Tendsto (fun j => BL.tv (H j) (G j)/rate s H j) atTop (𝓝 (sInf D)) ∧
            Tendsto (fun j => (BL.tv (H j) (G j)-FP.dist s (H j))/rate s H j)
              atTop (𝓝 0) ∧
            Tendsto (fun j => BL.tv (H j) (G j)/FP.dist s (H j)) atTop (𝓝 1) := by
  have h := PZ.sequential hs hr hq hp
  have he' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall he⟩
  have hh := NC.sequence_budget le_rfl hs hr hf he ht hb
  dsimp only at hh
  rw [(matching hs hq hp h hr).2] at hh
  obtain ⟨h₁,h₂⟩ := hh.mp ((relative_iff hs hq hp h he').mp hf')
  have h₃ := NC.near_sequence le_rfl hs hf he ht hb h₁
  obtain ⟨k,m,o,w,X,U,hk,hl,_,hK,z,hz,x,hx,_,hT,_⟩ :=
    PE.extract hs hr (h₃.comp hp'.tendsto_atTop)
  exact ⟨k,m,o,w,X,U,hk,hl,hK,z,hz,x,hx,fitted_optimizers hs hr hq hp hl hx hT
    (h₂.comp (hp'.tendsto_atTop.comp hk.tendsto_atTop))⟩

end Planar.PW