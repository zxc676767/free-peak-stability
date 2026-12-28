import BBWFit
import BBXCoefficient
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


variable {f₀ : ℝ → Space (n+1) → ℝ}

theorem envelope (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hf : Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) f₀)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu (n+1) s)
    (hC : ∀ᶠ j in atTop, BL.tv (f₀ (D j)) (H j) ≤ C*D j) :
    2*C*volume.real (cut (n+1) ε) ∈ BBX.levels (n+1) (bill s ε η) := by
  have hk := OP.center_body (cut_solid hn hε) (mark (n+1) ε)
  have hz : 0∈NJ.center (cut (n+1) ε) (mark (n+1) ε) := by
    simpa only [NJ.center,mem_preimage,add_zero] using mark_mem hn hε
  obtain ⟨β,x,h⟩ := compact (G:=f₀ ∘ D) hn hs hk hz (cut_solid hn hη)
    (interior_subset (cut_interior hn hη)) hd hD
    (Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun _ hy => (hf _ (hd j)).2.1 _ hy.le⟩)
    hH hC
  exact ⟨β,x,fun _ hc => h.full hn hs hε hη hc⟩

theorem infimum (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hf : Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) f₀)
    {A : ℝ} (ha : ∀ u ∈ BBX.levels (n+1) (bill s ε η), A ≤ u) :
    ∀ c : ℝ, c<A/(2*volume.real (cut (n+1) ε)) →
      ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f₀ d) := by
  refine BBZ.distance (by omega) hs ?_
  intro D hd hD H C hH hC
  have h := ha _ (envelope hn hs hε hη hf hd hD hH hC)
  rw [div_le_iff₀ (mul_pos two_pos (cut_solid hn hε).pos)]
  exact h.trans_eq (by ring)

theorem survival (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
      unmarked (n+1) s ε η < marked (n+1) s ε η ∧
      ∀ f₀, Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) f₀ →
      ∀ c : ℝ, c<marked (n+1) s ε η/(2*volume.real (cut (n+1) ε)) →
      ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f₀ d) := by
  filter_upwards [minima hn hs,eventually_mem_nhdsWithin] with ε h hε
  intro η hη he
  have h₀ : ε∈Ioo (0:ℝ) 1 := ⟨hε,he.trans hη.2⟩
  exact ⟨BBX.strict hn hs h₀.1 he,fun _ hf =>
    infimum hn hs h₀ hη hf (fun _ hx => (h η he).1.1.2 hx)⟩

end Planar.BBW
