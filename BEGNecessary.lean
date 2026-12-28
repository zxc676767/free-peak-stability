import BEGMark
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEG
open Dimension ND NP NJ OP OQ BL HG JS LU Ref YR BAR BAG
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K X : Set (Space (m+2))} {J U A B : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

set_option maxHeartbeats 1000000 in
theorem fixed (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) (hr : Best s P (BDP.C m s))
    (he : ∀ j, MeasurePreserving (E j) volume volume) (ho : Tendsto O atTop (𝓝 p))
    (hw : Tendsto W atTop (𝓝 0))
    (hal : Aligned K
      (fun j => move (normalized (P j) v (E j) (O j)) (-W j) 0)
      (fun j => move (normalized (P j) u (E j) (O j)) (W j) 0)
      J (BAH.rate s P) F) (hc : ICX.Factored K F) :
    BEY.Shape s K p := by
  obtain ⟨ha,hm⟩ := BAH.explicit_nesting (by omega) hs h hf E O W 0
  have hu := Ref.T_pos s h.lo
  have hv := Ref.T_pos s (h.lo.trans h.hi)
  have hi : Ref.T s u/Ref.T s v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos hu hv,(div_lt_one hv).mpr (Ref.T_strict s h.hi)⟩
  have ht := anchor ha hi.2 ho hw
  have hp := IAC.focus_mem hal ha hi hm strictMono_id ht
  have hreal := IGH.nested hal hs hc hp ht ha hi hm
  obtain ⟨Q,hQ,hfit⟩ := BAG.gauge (O:=O) (W:=W) (z:=0) (E:=E) hs h hf he hal hp hreal
  obtain ⟨hn,hfin,_⟩ := OR.attain hal
  have hb := OW.boundary (e:=E) (o:=O) (w:=W) (z:=0) (OW.closure _) hs h hf he hal hfin hn
  exact BEZ.shape hs h hal hb hQ hfit hp hr

set_option maxHeartbeats 1500000 in
theorem necessary (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Tendsto P atTop (near (m+2) s)) (hr : Best s P (BDP.C m s))
    (he : ∀ j, MeasurePreserving (E j) volume volume) (ho : Tendsto O atTop (𝓝 p))
    (ha : Near K (fun j => normalized (P j) u (E j) (O j)))
    (hb : Near K (fun j => normalized (P j) v (E j) (O j))) :
    BEY.Shape s K p := by
  obtain ⟨R,D,hR,hD,hg⟩ := BEL.good hs h hk hf ha hb he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  let r := fun j => j+N
  have ht (j) := hN (r j) (Nat.le_add_left N j)
  obtain ⟨w,l,X,hl,hx,hd,hfull⟩ := LU.fixed_compactness (by omega) hf N
    (e:=E ∘ r) (z:=O ∘ r) hR hD ht
  let i := r ∘ l
  have hi' : Tendsto i atTop atTop := (tendsto_add_atTop_nat N).comp hl.tendsto_atTop
  let A := fun j => normalized (P (i j)) u (E (i j)) (O (i j))
  let B := fun j => normalized (P (i j)) v (E (i j)) (O (i j))
  unfold Near at ha hb
  have hA : Near K A := ha.comp hi'
  have hB : Near K B := hb.comp hi'
  have h₁ (j) : PR.Solid (A j) := (ht (l j)).2.1
  have h₂ (j) : PR.Solid (B j) := (ht (l j)).2.2.1
  have hX := midpoint hk hx h₁ h₂ hA hB hd
  subst X
  obtain ⟨g,hg',hal⟩ := hfull 0 hi
  have hc := ICY.component_factored hk hi hg'
  have hz : NJ.center K 0 = K := by ext x; simp [NJ.center]
  rw [hz] at hal hc
  have hw := BEJ.shift (w:=w ∘ l) hk h₁ hA hal.nearB
  unfold Best at hr
  exact fixed (P:=P ∘ i) hs h (hf.comp hi') (hr.comp hi') (E:=E ∘ i)
    (fun j => he (i j)) (ho.comp hi') hw hal hc

end Planar.BEG
