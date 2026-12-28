import BBRAttain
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

set_option maxHeartbeats 600000 in
theorem subsequence (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hf : Realizes s (cut (n+1) ε) (cut (n+1) η) (mark (n+1) ε) F)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu (n+1) s)
    (hw : ∀ᶠ j in atTop, 0∈L j ∧ YL.Shape s (F (D j)) (H j) (L j) (Z j) (b j))
    (htv : Tendsto (fun j => BL.tv (F (D j)) (H j)/D j) atTop (𝓝 C)) :
    ∃ (i : ℕ → ℕ) (β : ℝ) (x : Space (n+1)), StrictMono i ∧
      Tendsto (fun j => b (i j)/D (i j)) atTop (𝓝 β) ∧
      Tendsto (fun j => (D (i j))⁻¹ • Z (i j)) atTop (𝓝 x) ∧
      ∀ c∈Ioo (-1:ℝ) 1, bill s ε η c β x ≤ 2*C*volume.real (cut (n+1) ε) := by
  let K := NJ.center (cut (n+1) ε) (mark (n+1) ε)
  let P := cut (n+1) η
  let G := F ∘ D
  have hk := OP.center_body (cut_solid hn hε) (mark (n+1) ε)
  have hp := cut_solid hn hη
  have hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+D j • P :=
    Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun _ hy => (hf _ (hd j)).2.1 _ hy.le⟩
  have hm := BBZ.peak hn hs hk hp hd hD hG
  have ha := inv_pos.mpr (mul_pos hk.pos (FG.J_pos hs))
  have hz : 0∈K := by simpa only [K,NJ.center,mem_preimage,add_zero] using mark_mem hn hε
  have htv' : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ (C+1)*D j := by
    filter_upwards [htv.eventually_lt_const (lt_add_one C)] with j hj
    exact ((div_lt_iff₀ (hd j)).mp hj).le
  obtain ⟨y,t,B,hy,ht,p,hp',hc⟩ := BBZ.select hd (hG.mono fun _ hj => hj.1)
    (hH.mono fun _ hj => hj.1) ha hm htv'
  have hu := hp'.tendsto_atTop
  obtain ⟨q,β,x,hq,hb,hz'⟩ := recorded (G:=G ∘ p) (H:=H ∘ p) (d:=D ∘ p)
    (W:=L ∘ p) (a:=b ∘ p) (z:=Z ∘ p) (by omega) (hu.eventually hw) hk hz hp
    (interior_subset (cut_interior hn hη)) (fun _ => hd _) (hD.comp hu) (hu.eventually hG)
    (hu.eventually hH) hy ht hc
  have he := (hp'.comp hq).tendsto_atTop
  have h := attain (H:=H ∘ (p ∘ q)) (D:=D ∘ (p ∘ q)) (L:=L ∘ (p ∘ q))
    (Z:=Z ∘ (p ∘ q)) (b:=b ∘ (p ∘ q)) hn hs hε hη hf (fun _ => hd _) (hD.comp he)
    (he.eventually (hH.mono fun _ hj => hj.1)) (he.eventually hw) (htv.comp he) hb hz'
  exact ⟨p ∘ q,β,x,hp'.comp hq,hb,hz',fun _ hh => h.full hn hs hε hη hh⟩

end Planar.BBR
