import BDWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BAV BCQ

theorem budget {j : ℕ} {X Y : Set (Space (j+2))} {v : ι → Dual (j+2)} {u : Space (j+2)}
    (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hf : Facets (NJ.center X u) v h m) (he : 0<OQ.Q X X Y) :
    ∃ (F : ℝ → Space (j+2) → ℝ) (D : ℝ → ℝ), Realizes s X Y u F ∧
      Tendsto D (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ b in 𝓝[>] (0:ℝ), V.errorV s (F (D b))=b) ∧
      Tendsto (fun b => FP.dist s (F (D b))/Real.sqrt b) (𝓝[>] (0:ℝ))
        (𝓝 (value (BCL.bill s v h (fun i => supVal Y (v i)) m)/(2*volume.real X)/
          Real.sqrt (OQ.Q X X Y))) := by
  obtain ⟨F,hF,ht⟩ := marked_laws hs hk hp hz
  obtain ⟨D,hd,hb,hr⟩ := invert he (continuous_error hs hk hp hF) ht
  refine ⟨F,D,hF,hd,hb,?_⟩
  have ha := ((distance (by omega) hs hk hz hp hf hF).comp hd).mul hr
  rw [←mul_div_assoc,mul_one] at ha
  refine ha.congr' ?_
  filter_upwards [hd.eventually eventually_mem_nhdsWithin] with b h
  simp only [Function.comp_apply,Pi.mul_apply,←mul_div_assoc,
    div_mul_cancel₀ _ (show 0<D b from h).ne']

end Planar.BDW
