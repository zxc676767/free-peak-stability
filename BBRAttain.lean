import BBRTwo
import BBUResult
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

theorem attain (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hf : Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) F)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hw : ∀ᶠ j in atTop, 0∈L j ∧ YL.Shape s (F (D j)) (H j) (L j) (Z j) (b j))
    (htv : Tendsto (fun j => BL.tv (F (D j)) (H j)/D j) atTop (𝓝 C))
    (hb : Tendsto (fun j => b j/D j) atTop (𝓝 β))
    (hz : Tendsto (fun j => (D j)⁻¹ • Z j) atTop (𝓝 x)) :
    Fit s C (NJ.center (cut (n+1) ε) (mark (n+1) ε)) (cut (n+1) η) β x := by
  let K := NJ.center (cut (n+1) ε) (mark (n+1) ε)
  let P := cut (n+1) η
  let G := F ∘ D
  have hk := OP.center_body (cut_solid hn hε) (mark (n+1) ε)
  have hp := cut_solid hn hη
  have hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+D j • P :=
    Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun _ hy => (hf _ (hd j)).2.1 _ hy.le⟩
  have hm := BBZ.peak hn hs hk hp hd hD hG
  have ha := inv_pos.mpr (mul_pos hk.pos (FG.J_pos hs))
  refine ⟨D,_,_,L,G,H,hd,hD,hb,hz,hw.mono fun _ h =>
    ⟨h.2.body.compact,h.2.body.convex,h.1⟩,hG,hH,?_,?_⟩
  · intro y hy
    have hh := (hD.mul hb).const_add (T s y)
    rw [zero_mul,add_zero] at hh
    filter_upwards [hw,hh.eventually_const_lt (T_pos s hy)] with j hj hj'
    change 0<T s y+D j*(b j/D j) at hj'
    rw [mul_div_cancel₀ _ (hd j).ne'] at hj'
    rw [smul_inv_smul₀ (hd _).ne',mul_div_cancel₀ _ (hd _).ne']
    exact hj.2.slices y hj'
  intro B hB
  have hh := (htv.const_mul 2).mul (hm.inv₀ ha.ne')
  rw [inv_inv,←mul_assoc] at hh
  filter_upwards [hh.eventually_lt_const hB] with j hj
  change 2*(BL.tv (F (D j)) (H j)/D j)*(M (G j))⁻¹<B at hj
  exact le_trans (le_of_eq (by unfold G; simp only [Function.comp_apply];ring)) hj.le

end Planar.BBR
