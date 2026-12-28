import BBWProbe
import BBWActual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT BAT BBF NP BBX BAV
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {l : Dual (n+1)} {b : ℕ → ℝ} {ε η β u C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}


theorem homogeneous {n : ℕ} (s c r : ℝ) (ha : 0≤a) :
    BBX.contact n s c (a*r)=a*BBX.contact n s c r ∧
    ordinary n s c (a*r)=a*ordinary n s c r := by
  simp only [BBX.contact,ordinary,mul_add,←mul_assoc a _ (price _ _ _),
    ←mul_assoc a _ (ICZ.priceStar _ _ _),mul_max_of_nonneg _ _ ha,mul_zero,mul_neg]
  all_goals constructor <;> ring

set_option maxHeartbeats 700000 in
theorem patches [DecidableEq ι] {v : ι → Dual (n+1)} (o : ι)
    (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hp : PR.Solid P) (w : ∀ i, Patch K (v i))
    (h₀ : (w o).q=0) (hdj : Pairwise (Disjoint on fun i => (w i).region))
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β)) (hZ : Tendsto Z atTop (𝓝 x))
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hFit : ∀ y>0, ∀ᶠ j in atTop,
      HI.slice (H j) (M (G j)) y = BL.shell (L j) (D j • Z j) (T s y+D j*b j))
    (hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*D j)≤C) :
    (∑ i, volume.real (w i).F/(w i).z *
      (let r := supVal P (v i)-v i x-β*supVal K (v i)
       if i=o then BBX.contact (n+1) s c r else ordinary (n+1) s c r))*FG.J (n+1) s 0 ≤ C := by
  let A := fun i => volume.real (w i).F/(w i).z*(supVal P (v i)-v i x-β*supVal K (v i))
  have ha (i) : IsCompact (w i).region :=
    (window_props (w i).hF (w i).hv (w i).h0 (w i).ha (w i).e).1.image
      (continuous_const.add continuous_id)
  obtain ⟨ho,h0,hflat⟩ := anchor (w o) h₀
  have hx (i) (y) (hy : 0<y) := projected (w i) hk hp hd hD hb hZ (T_pos s hy)
    (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) (Or.inl rfl)
  simp only [one_pow,mul_one] at hx
  have h := actual (A₀:=A) (r:=fun j y => T s y+D j*b j) o hn hs hc hk.compact hp.compact
    ha hdj ho h0 hflat hd hx (fun y hy t ht =>
      projected (w o) hk hp hd hD hb hZ (T_pos s hy) ht (Or.inr h₀))
    (fun y _ => scale hD hb (T s y)) hw hG hH hFit hC
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hq := homogeneous (n:=n+1) s c (supVal P (v i)-v i x-β*supVal K (v i))
    (div_nonneg (show 0 ≤ volume.real (w i).F from measureReal_nonneg) (w i).hz.le)
  dsimp only [A]
  split <;> simp only [hq.1,hq.2]

end Planar.BBW
