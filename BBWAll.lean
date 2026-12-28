import BBXResult
import BBFResult
import BBWPatches
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH BAT BBF NP BBX BAV
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {l : Dual (n+1)} {b : ℕ → ℝ} {ε η β u C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}


set_option maxHeartbeats 950000 in
theorem all_faces (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (hc : c∈Ioo (-1:ℝ) 1)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β)) (hZ : Tendsto Z atTop (𝓝 x))
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y •
      NJ.center (cut (n+1) ε) (mark (n+1) ε) + D j • cut (n+1) η)
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hFit : ∀ y>0, ∀ᶠ j in atTop,
      HI.slice (H j) (M (G j)) y = BL.shell (L j) (D j • Z j) (T s y+D j*b j))
    (hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*D j)≤C) :
    bill s ε η c β x*FG.J (n+1) s 0 ≤ C := by
  have hk := OP.center_body (cut_solid hn hε) (mark (n+1) ε)
  have hp := cut_solid hn hη
  have h (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : t^n*bill s ε η c β x*FG.J (n+1) s 0 ≤ C := by
    obtain ⟨w,h₀,hdis,hm⟩ := exhaust hn hε ht
    have hl := patches (pole (n+1)) hn hs hc hk hp w h₀ hdis hd hD hb hZ hw hG hH hFit hC
    simp_rw [hm,mul_assoc (t^n)] at hl
    rw [← Finset.mul_sum,facets hn hε hη] at hl
    exact hl
  have ht : Tendsto (fun t => t^n*bill s ε η c β x*FG.J (n+1) s 0) (𝓝[<] (1:ℝ))
      (𝓝 (1^n*bill s ε η c β x*FG.J (n+1) s 0)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1))).pow n |>.mul_const _).mul_const _
  rw [one_pow,one_mul] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin, (show ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t from
    (show ∀ᶠ t in 𝓝 (1:ℝ), 0<t from Ioi_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with t h₁ h₀
  exact h t ⟨h₀,h₁⟩

end Planar.BBW
