import NIInvert
import HBInvert

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BP BL Ref
variable {m : ℕ} {D : Motion (m+2) ι} {P : Polynomial ℝ}

namespace Motion

theorem Spectrum.exact (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hc : 0<(D.X P)^2-D.Z P) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun ε => g ε/Real.sqrt ε) (𝓝[>] 0) (𝓝 (1/Real.sqrt ((D.X P)^2-D.Z P))) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        Law s (D.lawFn s (g ε)) ∧ V.errorV s (D.lawFn s (g ε))=ε ∧
        FP.dist s (D.lawFn s (g ε)) ≤ FP.modulus (m+2) s ε ∧
        ∀ y>0, level (D.lawFn s (g ε)) y=(T s y) • cell D.L D.h+g ε • cell D.L D.w := by
  let A := FG.series m s (D.X P) (D.Z P) (FG.rest m s (D.R P))
  let f (t : ℝ) := FG.vgap (m+2) s (A t)
  have h : ∀ i, Continuous (fun t => A t i) := by
    intro i
    unfold A FG.series FG.rest
    fun_prop
  have he : 0<A 0 0 := by simpa [A,FG.series] using FG.J_pos hs
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt f t := by
    filter_upwards [((h 0).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_const_lt he]
      with t ht
    exact continuousAt_const.sub (((h 2).continuousAt.div (h 0).continuousAt ht.ne').sub
      (((h 1).continuousAt.div (h 0).continuousAt ht.ne').pow 2))
  obtain ⟨g,hg,heq,hlim⟩ := invert hc hf (FG.series_limit hs _ _ (FG.rest_cont m s (D.R P)))
  refine ⟨g,hg,hlim,?_⟩
  filter_upwards [hg.eventually self_mem_nhdsWithin,hg.eventually (hP.laws hs),heq] with ε ht hl he'
  have hv (y : ℝ) (hy : 0<y) :
      volume.real (level (D.lawFn s (g ε)) y)=D.V₀*FG.poly m (D.X P) (D.Z P) (D.R P) (g ε) (T s y) := by
    rw [hl.2.2 _ hy.le,hP.volume_eq ht (T_pos s hy)]
  have hz : V.errorV s (D.lawFn s (g ε))=ε := by
    rw [(FG.volume_rules (P:=FG.poly m (D.X P) (D.Z P) (D.R P) (g ε) ∘ T s)
      (by omega) hs hl.1 hv).2,FG.vgap,FG.poly_moment hs _ _ _ _ (by decide : 2≤2),
      FG.poly_moment hs _ _ _ _ (by decide : 1≤2),FG.poly_moment hs _ _ _ _ (by decide : 0≤2)]
    exact he'
  exact ⟨hl.1,hz,HB.modulus_le (by omega) hs hl.1 hz.le,
    fun y hy => (hl.2.2 y hy.le).trans (D.hf.minkowski (T_pos s hy) ht)⟩

end Motion

end Planar.NI
