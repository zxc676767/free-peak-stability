import BDWLevel
import BDWMajor
import BDSResult
import BDDResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BAV BCQ
variable {F : ℝ → Space (n+1) → ℝ} {D : ℕ → ℝ} {y : ℝ}


set_option maxHeartbeats 1200000 in
theorem upper (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hk : PR.Solid K) (hz : 0∈K)
    (hf : Facets K l h m) (hp : PR.Solid P) (hg : ∀ i,g i=supVal P (l i))
    (hF : Realizes s K P 0 F) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) :
    ∀ c : ℝ, value (BCL.bill s l h g m)/(2*volume.real K)<c →
    ∀ᶠ j in atTop, FP.dist s (F (D j))/D j<c := by
  obtain ⟨c,_,β,x,_,_,_,_,hP,hQ⟩ := BDS.choose hn hs (weights hf) l h g
  let r := fun i => g i-l i x-β*h i
  let b := fun i => BDS.move (n+1) s c (h i) (r i)
  let W := fun j => trial l h b (D j)
  let Z := fun j => D j • x
  let A := fun y => XT.w (n+1) s y *
    (∑ i, m i*BDS.plus (n+1) (h i) (b i) (r i*(T s y)⁻¹))
  let B := fun y => XT.w (n+1) s y *
    (∑ i, m i*BDS.minus (n+1) (h i) (b i) (r i*(T s y)⁻¹))
  have ht : Tendsto D atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall hd⟩
  obtain ⟨V,C,hw⟩ := majorant hn hk hz hf hp hF b β x
  have hi := ht.eventually hw
  have hm := BBZ.peak_marked hn hs hk hp hd hD hF
  have hp' (y) (hy : 0<y) := level_limit hk hz hf hp hg hF b β x hy
  have hv := hk.pos
  have hj := FG.J_pos hs
  intro z hz'
  refine BDD.upper (G:=F ∘ D) (p:=Z) (W:=W) (β:=β) (P:=A) (Q:=B) (V:=V) (C:=C)
    (B:=FG.J (n+1) s 0*value (BCL.bill s l h g m)/2) hn hs
    (Eventually.of_forall fun j => (hF _ (hd j)).1) (hi.mono fun _ h => h.1)
    hd hD (inv_pos.mpr (mul_pos hv hj)) hm
    (fun y hy => (hp' y hy).1.comp ht) (fun y hy => (hp' y hy).2.comp ht)
    (hi.mono fun _ h => h.2) hP hQ z ?_
  refine lt_of_eq_of_lt ?_ hz'
  field_simp
  ring

end Planar.BDW
