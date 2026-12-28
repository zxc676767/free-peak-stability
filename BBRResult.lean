import BBRSub
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBR
open BBW BBZ
open Dimension ND Ref HG BAP YH BAT BBF NP BBX BAV
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {l : Dual (n+1)} {b : ℕ → ℝ} {ε η β u C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}


variable {F : ℝ → Space (n+1) → ℝ}

set_option maxHeartbeats 800000 in
theorem rigidity (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
    ∀ F, Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) F →
    ∀ (D : ℕ → ℝ) (H : ℕ → Space (n+1) → ℝ) (L : ℕ → Set (Space (n+1)))
      (Z : ℕ → Space (n+1)) (b : ℕ → ℝ),
    (∀ j, 0<D j) → Tendsto D atTop (𝓝 0) →
    (∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu (n+1) s) →
    (∀ᶠ j in atTop, 0∈L j ∧ YL.Shape s (F (D j)) (H j) (L j) (Z j) (b j)) →
    Tendsto (fun j => (BL.tv (F (D j)) (H j)-FP.dist s (F (D j)))/D j) atTop (𝓝 0) →
    Tendsto (fun j => (b j/D j,(D j)⁻¹ • Z j)) atTop (𝓝 (1,mark (n+1) ε)) := by
  filter_upwards [BBX.minima hn hs,BBU.distance hn hs,eventually_mem_nhdsWithin]
    with ε hm hu h₀
  intro η hη he F hf D H L Z b hd hD hH hw htv
  have hε : ε∈Ioo (0:ℝ) 1 := ⟨h₀,he.trans hη.2⟩
  have hh := (hu η hη he F hf).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall hd⟩)
  have ht := htv.add hh
  simp only [Function.comp_apply,sub_div,sub_add_cancel,zero_add] at ht
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨p,β,x,_,hb,hz,hprice⟩ := subsequence (D:=D ∘ q) (L:=L ∘ q) (H:=H ∘ q)
    (Z:=Z ∘ q) (b:=b ∘ q) hn hs hε hη hf (fun _ => hd _) (hD.comp hq)
    (hq.eventually hH) (hq.eventually hw) (ht.comp hq)
  have hp := (cut_solid hn hε).pos
  rw [show 2*(marked (n+1) s ε η/(2*volume.real (cut (n+1) ε)))*
    volume.real (cut (n+1) ε)=marked (n+1) s ε η by field_simp;ring] at hprice
  obtain ⟨rfl,rfl⟩ := ((hm η he).1.2 β x).mp hprice
  exact ⟨p,hb.prodMk_nhds hz⟩

end Planar.BBR
