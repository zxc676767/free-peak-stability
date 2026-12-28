import BCPPrice
import BBZAlign
import BBZSolve
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCP
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}


theorem pair (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+d j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu n s)
    (hy : 0<y) (ht : y<t)
    (hc : ∀ j, XU.density (G j) (H j) (d j) y ≤ C ∧
      XU.density (G j) (H j) (d j) t ≤ C) :
    ∃ (p : ℕ → ℕ) (W : ℕ → Set (Space n)) (b : ℕ → ℝ) (X : ℕ → Space n)
      (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto X atTop (𝓝 x) ∧
      ∀ᶠ j in atTop, 0∈W j ∧ YL.Shape s (G (p j)) (H (p j)) (W j)
        (d (p j) • X j) (d (p j)*b j) := by
  have h (j : ℕ) : ∃ W z a, (Law s (G j) ∧ Law s (H j) ∧
      BL.mean (H j) = Center.mu n s) → 0∈W ∧ YL.Shape s (G j) (H j) W z a := by
    by_cases he : Law s (G j) ∧ Law s (H j) ∧ BL.mean (H j) = Center.mu n s
    · obtain ⟨W,z,a,hh⟩ := BBZ.shape hn hs he.1 he.2.1 he.2.2
      exact ⟨W,z,a,fun _ => hh⟩
    exact ⟨∅,0,0,fun h₀ => False.elim (he h₀)⟩
  choose W z a hw using h
  have hw' : ∀ᶠ j in atTop, 0∈W j ∧ YL.Shape s (G j) (H j) (W j) (z j) (a j) :=
    (hG.and hH).mono fun j hj => hw j ⟨hj.1.1,hj.2⟩
  let k := fun j => BBZ.ratio s (a j) y t
  have hκ (j) : 0<k j := BBZ.ratio_pos _ _ _ _
  let A := fun j => BBZ.adjust s (G j) (H j) y
  let Q := fun j => BBZ.adjust s (G j) (H j) t
  let Z := fun j => BBZ.factor s y t (k j) • z j
  have hh := hH.mono fun _ hj => hj.1
  obtain ⟨hA,B₁,_,hB⟩ := BCP.point hk hp hd hd' hG hh hy (fun j => (hc j).1)
  obtain ⟨hQ,B₂,_,hC⟩ := point hk hp hd hd' hG hh (hy.trans ht) (fun j => (hc j).2)
  have he : ∀ᶠ j in atTop, A j=shell (Q j) (Z j) (k j) ∧ IsCompact (A j) ∧
      k j-1=a j*BBZ.factor s y t (k j) := by
    filter_upwards [hw',hA.eventually_const_lt hk.pos,hQ.eventually_const_lt hk.pos] with j hj hj' hj''
    exact BBZ.transfer hj.2 hy (hy.trans ht) hj' hj'' rfl
  obtain ⟨p,β,x,hp',ha,hx⟩ := BBZ.align (z:=Z) (A:=A) (Q:=Q) hn hk hz hκ hd hd'
    (he.mono fun _ hj => ⟨hj.1,hj.2.1⟩) hA hQ hB hC
  have hu := hp'.tendsto_atTop
  obtain ⟨hb,hx'⟩ := BBZ.solve (s:=s) (k:=k ∘ p) (b:=a ∘ p) (z:=z ∘ p) (d:=d ∘ p)
    (fun _ => hd _) (hd'.comp hu) hy ht
    (hu.eventually (he.mono fun _ hj => hj.2.2)) ha hx
  refine ⟨p,W ∘ p,_,_,_,_,hp',hb,hx',?_⟩
  filter_upwards [hu.eventually hw'] with j hj
  dsimp only [Function.comp_apply]
  rw [smul_inv_smul₀ (hd _).ne',mul_div_cancel₀ _ (hd _).ne']
  exact hj

end Planar.BCP
