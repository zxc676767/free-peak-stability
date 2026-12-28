import BCWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open YH BAT BAV
variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}

open BCQ

theorem cluster (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : p∈K) (hp : PR.Solid P)
    (hF : Facets (NJ.center K p) v h m) {f : ℝ → Space (n+1) → ℝ}
    (hf : Realizes s K P p f) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H₀ j) ∧ BL.mean (H₀ j)=Center.mu (n+1) s)
    (hC : ∀ C>value (BCL.bill s v h (fun i => supVal P (v i)) m)/(2*volume.real K),
      ∀ᶠ j in atTop, BL.tv (f (D j)) (H₀ j) ≤ C*D j) :
    ∃ (i : ℕ → ℕ) (W : ℕ → Set (Space (n+1))) (b : ℕ → ℝ) (Z : ℕ → Space (n+1))
      (β : ℝ) (x : Space (n+1)), StrictMono i ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto Z atTop (𝓝 x) ∧
      optimal (BCL.bill s v h (fun i => supVal P (v i)) m) β x ∧
      (∀ᶠ j in atTop, IsCompact (W j) ∧ Convex ℝ (W j) ∧ 0∈W j) ∧
      (∀ y>0, ∀ᶠ j in atTop, HI.slice (H₀ (i j)) (M (f (D (i j)))) y =
        BL.shell (W j) (D (i j) • Z j) (T s y+D (i j)*b j)) := by
  let T₀ := NJ.center K p
  let V := value (BCL.bill s v h (fun i => supVal P (v i)) m)
  let C := V/(2*volume.real K)
  let G := f ∘ D
  have h₀ : 0∈T₀ := by simpa [T₀,NJ.center] using hz
  have ht := OP.center_body hk p
  have hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • T₀ + D j • P :=
    Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun _ hy => (hf _ (hd j)).2.1 _ hy.le⟩
  have hm := BBZ.peak hn hs ht hp hd hD hG
  obtain ⟨i,W,b,Z,β,x,hi,hb,hZ,hw,hfit⟩ := BCP.extract (by omega) hs ht h₀ hp
    hd hD hG hH (inv_pos.mpr (mul_pos ht.pos (FG.J_pos hs))) hm (hC _ (lt_add_one C))
  have hu := hi.tendsto_atTop
  refine ⟨i,W,b,Z,β,x,hi,hb,hZ,?_,hw,hfit⟩
  intro c hc
  have hv := mul_pos two_pos hk.pos
  apply (div_le_div_iff_of_pos_right hv).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have H : BBW.Fit s a T₀ P β x :=
    ⟨D ∘ i,b,Z,W,G ∘ i,H₀ ∘ i,fun j => hd _,hD.comp hu,hb,hZ,hw,hu.eventually hG,
      hu.eventually (hH.mono fun _ hj => hj.1),hfit,
      fun _ hB => hu.eventually (BBZ.cap hn hs ht hp hd hD hG (hC a ha) hB)⟩
  have hh := full hn hs hc ht h₀ hp hF H
  rw [OP.center_vol] at hh
  exact (div_le_iff₀ hv).mpr (hh.trans_eq (by ring))

end Planar.BCW
