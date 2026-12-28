import BBWAll
import BBZDistance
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


def Fit (s C : ℝ) (K P : Set (Space (n+1))) (β : ℝ) (x : Space (n+1)) : Prop :=
  ∃ (D b : ℕ → ℝ) (Z : ℕ → Space (n+1)) (L : ℕ → Set (Space (n+1)))
    (G H : ℕ → Space (n+1) → ℝ),
    (∀ j, 0<D j) ∧ (Tendsto D atTop (𝓝 0)) ∧
    (Tendsto b atTop (𝓝 β)) ∧ (Tendsto Z atTop (𝓝 x)) ∧
    (∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j) ∧
    (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P) ∧
    (∀ᶠ j in atTop, Law s (H j)) ∧
    (∀ y>0, ∀ᶠ j in atTop,
      HI.slice (H j) (M (G j)) y = BL.shell (L j) (D j • Z j) (T s y+D j*b j)) ∧
    ∀ B, 2*C*volume.real K*FG.J (n+1) s 0 < B →
      ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*D j) ≤ B

theorem compact (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P) (hp₀ : 0∈P)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu (n+1) s)
    (hC : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ C*D j) :
    ∃ β x, Fit s C K P β x := by
  have hm := BBZ.peak hn hs hk hp hd hD hG
  obtain ⟨i,W,b,Z,β,x,hi,hb,hZ,hw,hfit⟩ := BBZ.extract (by omega) hs hk hz hp hp₀
    hd hD hG hH (inv_pos.mpr (mul_pos hk.pos (FG.J_pos hs))) hm hC
  have ht := hi.tendsto_atTop
  exact ⟨β,x,D ∘ i,b,Z,W,G ∘ i,H ∘ i,fun j => hd _,hD.comp ht,hb,hZ,hw,ht.eventually hG,
    ht.eventually (hH.mono fun _ hj => hj.1),hfit,
    fun _ hB => ht.eventually (BBZ.cap hn hs hk hp hd hD hG hC hB)⟩

theorem Fit.full (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (h : Fit s C (NJ.center (cut (n+1) ε) (mark (n+1) ε)) (cut (n+1) η) β x)
    (hc : c∈Ioo (-1:ℝ) 1) :
    bill s ε η c β x ≤ 2*C*volume.real (cut (n+1) ε) := by
  obtain ⟨D,b,Z,L,G,H,hd,hD,hb,hZ,hw,hG,hH,hfit,hC⟩ := h
  refine le_of_mul_le_mul_right ?_ (FG.J_pos hs)
  apply le_of_forall_gt_imp_ge_of_dense
  intro B hB
  rw [OP.center_vol] at hC
  exact all_faces hn hs hε hη hc hd hD hb hZ hw hG hH hfit (hC B hB)

end Planar.BBW
