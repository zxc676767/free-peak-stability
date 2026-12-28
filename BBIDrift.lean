import BBRResult
import BBIExact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

open Dimension ND BBR

set_option maxHeartbeats 800000 in
theorem drift (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η) :
    ∀ F, Realizes 0 (cut 3 ε) (cut 3 η) (mark 3 ε) F →
    ∀ (D : ℕ → ℝ) (H : ℕ → Space 3 → ℝ) (L : ℕ → Set (Space 3))
      (Z : ℕ → Space 3) (b : ℕ → ℝ),
    (∀ j, 0<D j) → Tendsto D atTop (𝓝 0) →
    (∀ᶠ j in atTop, Law 0 (H j) ∧ BL.mean (H j)=Center.mu 3 0) →
    (∀ᶠ j in atTop, 0∈L j ∧ YL.Shape 0 (F (D j)) (H j) (L j) (Z j) (b j)) →
    Tendsto (fun j => (BL.tv (F (D j)) (H j)-FP.dist 0 (F (D j)))/D j) atTop (𝓝 0) →
    Tendsto (fun j => (b j/D j,(D j)⁻¹ • Z j)) atTop (𝓝 (1,mark 3 ε)) := by
  intro F hf D H L Z b hd hD hH hw htv
  have hn : 1<3 := by decide
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have hh := (distance hε hη he F hf).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall hd⟩)
  have ht := htv.add hh
  simp only [Function.comp_apply,sub_div,sub_add_cancel,zero_add] at ht
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨p,β,x,_,hb,hz,hprice⟩ := BBR.subsequence (n:=2) (D:=D ∘ q) (L:=L ∘ q) (H:=H ∘ q)
    (Z:=Z ∘ q) (b:=b ∘ q) hn hs hε hη hf (fun _ => hd _) (hD.comp hq)
    (hq.eventually hH) (hq.eventually hw) (ht.comp hq)
  have hp := (cut_solid hn hε).pos
  rw [show 2*(marked 3 0 ε η/(2*volume.real (cut 3 ε)))*
    volume.real (cut 3 ε)=marked 3 0 ε η by field_simp;ring] at hprice
  obtain ⟨rfl,rfl⟩ := ((BBI.minima hε he).1.2 β x).mp hprice
  exact ⟨p,hb.prodMk_nhds hz⟩

end Planar.BBI
