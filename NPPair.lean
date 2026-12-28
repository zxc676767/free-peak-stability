import NPSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


theorem sup_midpoint (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (hm : C=JS.mix A B (1/2)) (p : Dual n) :
    2*supVal C p = supVal A p + supVal B p := by
  obtain ⟨a,ha',he,hmax⟩ := sup_bound ha p
  obtain ⟨b,hb',hf,hmax'⟩ := sup_bound hb p
  obtain ⟨c,hc',hg,hmax''⟩ := sup_bound hc p
  rw [hm,JS.mix,show (1:ℝ)-1/2=1/2 by norm_num] at hc'
  rcases hc' with ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  have hu : (1/2:ℝ) • a+(1/2:ℝ) • b ∈ C := by
    rw [hm,JS.mix,show (1:ℝ)-1/2=1/2 by norm_num]
    exact Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb')
  have hl := hmax'' _ hu
  simp only [map_add,map_smul,smul_eq_mul] at hg hl
  linarith only [hl,he,hf,hg,hmax x hx,hmax' y hy]

def pairChange (A B : Set (Space n)) (w : Space n) (δ : ℝ) (p : Dual n) :=
  (supVal A p - p w - (supVal B p + p w))/(2*δ)

theorem pair_eq (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (hm : C=JS.mix A B (1/2)) (w : Space n) (δ : ℝ) (p : Dual n) :
    pairChange A B w δ p = change A C w δ p := by
  have he := sup_midpoint ha hb hc hm p
  have hq : supVal B p = 2*supVal C p - supVal A p := by linarith only [he]
  unfold pairChange change
  rw [hq,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

def pairError (A B C K : Set (Space n)) (w z : Space n) (δ : ℝ)
    (W : Edge n) (ω : Dir n) :=
  |pairChange A B w δ (nu C z ω) - nu K z ω (W ω)|

theorem pair_error_eq (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (hm : C=JS.mix A B (1/2)) (K : Set (Space n)) (w z : Space n) (δ : ℝ) (W : Edge n) :
    pairError A B C K w z δ W = supportError A C K w z δ W := by
  ext ω
  rw [pairError,supportError,pair_eq ha hb hc hm]

end Planar.NP
