import YLSelect
import YLCompact
import YLFinish
import ZZSplit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


/-- Any sequence of comparison laws with bounded scaled cost has, after
subselection, a common parametrization on all positive levels, including
convergent first-order dilation and translation parameters. -/
theorem extract (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (g j) ≤ C*(l j*d j)) :
    ∃ (p : ℕ → ℕ) (W : ℕ → Set (Space (m+2))) (b : ℕ → ℝ) (X : ℕ → Space (m+2))
      (β : ℝ) (x : Space (m+2)) (t B : ℝ), StrictMono p ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto X atTop (𝓝 x) ∧ 0<t ∧
      ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j) ∧
        delta (W j) (YR.trial s (l (p j)) (d (p j)) (G (p j)) (b j) (X j) t) /
          (l (p j)*d (p j)) ≤ B ∧
        ∀ y>0, HI.slice (g (p j)) (M (G (p j))) y =
          shell (W j) ((l (p j)*d (p j)) • X j)
            (T s y+2*l (p j)+l (p j)*d (p j)*b j) := by
  obtain ⟨y,t,B,hy,ht,p,hp,hc⟩ := select hk hr hd hl hl' hs hG hg htv
  have hp' := hp.tendsto_atTop
  obtain ⟨q,W,b,X,β,x,hq,hb,hx,hw⟩ := compact (G:=G ∘ p) (g:=g ∘ p) (l:=l ∘ p)
    hk hz hf (ZZ.subrecovery hr hp') (fun _ => hd _) (hd'.comp hp') (fun _ => hl _)
    (hl'.comp hp') hs (hp'.eventually hG) (hp'.eventually hg) hy ht hc
  have hu := hp.comp hq
  have hv := hu.tendsto_atTop
  refine ⟨p ∘ q,W,b,X,β,x,y,B/XT.w (m+2) s y,hu,hb,hx,hy,?_⟩
  exact finish (G:=G ∘ (p ∘ q)) (g:=g ∘ (p ∘ q)) (l:=l ∘ (p ∘ q))
    hk hz (ZZ.subrecovery hr hv) (fun _ => hd _) (hd'.comp hv) (fun _ => hl _)
    (hl'.comp hv) (hv.eventually hG) (hv.eventually hg) hy (fun j => (hc (q j)).1) hb hx hw

end Planar.YL
