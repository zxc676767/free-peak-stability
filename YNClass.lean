import YNChart
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YN
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

theorem select (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (htv : Tendsto (fun j => BL.tv (G j) (g j)/(l j*d j)) atTop (𝓝 (YJ.joint s Y F/(2*volume.real Y)))) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Optimal Y F s (G ∘ p) (g ∘ p) (d ∘ p) (l ∘ p) := by
  obtain ⟨p,W,b,X,β,x,t,B,hp,hb,hx,ht,hw⟩ :=
    YL.extract hk hz hf hr hd hd' hl hl' hs hG hg (C:=YJ.joint s Y F/(2*volume.real Y)+1)
      ((htv.eventually_lt_const (lt_add_one _)).mono fun j hj =>
        (div_le_iff₀ (mul_pos (hl j) (hd j))).mp hj.le)
  have hu := hp.tendsto_atTop
  obtain ⟨τ,hτ,hq,C,hw'⟩ := recenter (G:=G ∘ p) (g:=g ∘ p) (d:=d ∘ p) (l:=l ∘ p)
    (R:=R ∘ p) (W:=W) hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu)
    (fun _ => hl _) (hl'.comp hu) hs (hu.eventually hG) hb hx ht ⟨B,hw⟩
  let U := YJ.residual Y F β x
  obtain ⟨c,hc,hbal⟩ := YJ.balance_exists (by omega) hs (YJ.plus_nn (σ (m+2)) U)
    (YJ.minus_nn (σ (m+2)) U)
  exact ⟨p,hp,τ,β,c,x,b,X,W,hτ,hq,hb,hx,⟨C,hw'⟩,hc,hbal,
    (equality (G:=G ∘ p) (g:=g ∘ p) (d:=d ∘ p) (l:=l ∘ p) (R:=R ∘ p) (W:=W)
      hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu) (fun _ => hl _)
      (hl'.comp hu) hs (hu.eventually hG) (hu.eventually hg) hb hx hτ hq hw' hE
      (he.comp hu) hc hbal).mp (htv.comp hu)⟩

theorem classification (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto (fun j => BL.tv (G j) (g j)/(l j*d j)) atTop (𝓝 (YJ.joint s Y F/(2*volume.real Y))) ↔
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      Optimal Y F s (G ∘ p ∘ q) (g ∘ p ∘ q) (d ∘ p ∘ q) (l ∘ p ∘ q) := by
  constructor
  · intro htv p hp
    have hu := hp.tendsto_atTop
    exact select (G:=G ∘ p) (g:=g ∘ p) (d:=d ∘ p) (l:=l ∘ p) (R:=R ∘ p)
      hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu) (fun _ => hl _)
      (hl'.comp hu) hs (hu.eventually hG) (hu.eventually hg) hE (he.comp hu) (htv.comp hu)
  intro h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hbad
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨q,hq,t,β,c,x,b,X,W,ht,ht',hb,hx,⟨C,hw⟩,hc,hbal,hc',hV⟩ := h p hp
  have hu := (hp.comp hq).tendsto_atTop
  have ht₀ := (equality (G:=G ∘ p ∘ q) (g:=g ∘ p ∘ q) (d:=d ∘ p ∘ q)
    (l:=l ∘ p ∘ q) (R:=R ∘ p ∘ q) (W:=W)
    hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu) (fun _ => hl _)
    (hl'.comp hu) hs (hu.eventually hG) (hu.eventually hg) hb hx ht ht' hw hE
    (he.comp hu) hc hbal).mpr ⟨hc',hV⟩
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht₀ ε hε).exists
  exact h₁ (q j) hj

end Planar.YN
