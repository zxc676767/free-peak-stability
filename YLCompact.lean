import YLAlign
import YLSolve
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem compact (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hy : 0<y) (ht : y<t)
    (hc : ∀ j, XU.density (G j) (g j) (l j*d j) y ≤ C ∧
      XU.density (G j) (g j) (l j*d j) t ≤ C) :
    ∃ (p : ℕ → ℕ) (W : ℕ → Set (Space (m+2))) (b : ℕ → ℝ) (X : ℕ → Space (m+2))
      (β : ℝ) (x : Space (m+2)), StrictMono p ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto X atTop (𝓝 x) ∧
      ∀ᶠ j in atTop, Shape s (G (p j)) (g (p j)) (W j)
        ((l (p j)*d (p j)) • X j) (2*l (p j)+l (p j)*d (p j)*b j) := by
  have h (j : ℕ) : ∃ W z a, (Law s (G j) ∧ Law s (g j) ∧
      BL.mean (g j) = Center.mu (m+2) s) → Shape s (G j) (g j) W z a := by
    by_cases he : Law s (G j) ∧ Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s
    · obtain ⟨W,z,a,hh⟩ := shape (by omega) hs he.1 he.2.1 he.2.2
      exact ⟨W,z,a,fun _ => hh⟩
    exact ⟨∅,0,0,fun h₀ => False.elim (he h₀)⟩
  choose W z a hw using h
  have hw' : ∀ᶠ j in atTop, Shape s (G j) (g j) (W j) (z j) (a j) :=
    (hG.and hg).mono fun j hj => hw j ⟨hj.1.1,hj.2⟩
  let k := fun j => if 0<scale s (l j) (a j) y / scale s (l j) (a j) t
    then scale s (l j) (a j) y / scale s (l j) (a j) t else 1
  have hκ (j) : 0<k j := by
    unfold k
    split
    · assumption
    · exact one_pos
  let P := fun j => ZZ.adjusted s (l j) (G j) (g j) y
  let Q := fun j => ZZ.adjusted s (l j) (G j) (g j) t
  let Z := fun j => factor s (l j) y t (k j) • z j
  have hm := ZU.moving (a:=fun _ => y) (b:=fun _ => t) hk hz hf hr hd hd' hl hG
    (fun _ => hy) (fun _ => ht)
  obtain ⟨hp,B₁,h₁,hB⟩ := point hk hd hd' hl hl' hG hg hy (fun j => (hc j).1)
    hm.left hm.first
  obtain ⟨hq,B₂,h₂,hC⟩ := point hk hd hd' hl hl' hG hg (hy.trans ht) (fun j => (hc j).2)
    hm.right hm.last
  have he : ∀ᶠ j in atTop, P j=shell (Q j) (Z j) (k j) ∧ IsCompact (P j) ∧
      k j-1=(a j-2*l j)*factor s (l j) y t (k j) := by
    filter_upwards [hw',hp.eventually_const_lt hk.pos,hq.eventually_const_lt hk.pos] with j hj hj' hj''
    exact transfer hj (hl j) hy (hy.trans ht) hj' hj'' rfl
  obtain ⟨p,β,x,hp',ha,hx⟩ := align (d:=fun j => l j*d j) (z:=Z)
    hm hκ (fun j => mul_pos (hl j) (hd j)) (shift_pos s hy ht)
    (ZU.shift_limit s hl' hy (hy.trans ht)) (he.mono fun _ hj => ⟨hj.1,hj.2.1⟩)
    hp hq h₁ h₂ hB hC
  have hu := hp'.tendsto_atTop
  obtain ⟨hb,hx'⟩ := solve (s:=s) (k:=k ∘ p) (b:=a ∘ p) (z:=z ∘ p) (d:=d ∘ p) (l:=l ∘ p)
    (fun _ => hd _) (hd'.comp hu) (fun _ => hl _) (hl'.comp hu) hy ht
    (hu.eventually (he.mono fun _ hj => hj.2.2)) ha hx
  refine ⟨p,W ∘ p,_,_,β,x,hp',hb,hx',?_⟩
  filter_upwards [hu.eventually hw'] with j hj
  have hv := mul_pos (hl (p j)) (hd (p j))
  dsimp only [Function.comp_apply]
  rw [smul_inv_smul₀ hv.ne',mul_div_cancel₀ _ hv.ne',add_sub_cancel]
  exact hj

end Planar.YL
