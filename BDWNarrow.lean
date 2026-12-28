import BDWMeasure
import BDFResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BDF

def inset (b a : ι → ℝ) (i : ι) (δ : ℝ) : ι → ℝ :=
  fun j => if j=i then b i else min (b j-1) (min 0 (a j/δ))

def narrow (l : ι → Dual (n+1)) (h b a : ι → ℝ) (δ : ℝ) (i : ι) (t : ℝ) :=
  if h i=0 ∧ b i<0 ∧ a i/b i<1 then
    cone l h (inset b a i δ) i t ∩
      {x | l i x/(t*b i) ∈ Icc (max δ (a i/b i)) (1-δ)}
  else ∅

theorem narrow_compact (hk : IsCompact K) (hf : Facets K l h m)
    (b a : ι → ℝ) (δ : ℝ) (i : ι) (t : ℝ) : IsCompact (narrow l h b a δ i t) := by
  unfold narrow
  split
  · rename_i hi
    exact (cone_compact hk hf hi.1 _ _).inter_right
      (isClosed_Icc.preimage ((l i).continuous.div_const _))
  exact isCompact_empty

omit [Fintype ι] in
theorem squeeze_row (ha : 0≤u) (hb : δ≤r) (hc : r≤1)
    (hd : 0<δ) (ht : 0<t) (hv : v≤min 0 (s/δ)) :
    r*(u+t*v)≤u+t*s := by
  have hl : r*v ≤ s := (mul_le_mul_of_nonpos_right hb (hv.trans (min_le_left ..))).trans
    (by rw [mul_comm];exact (le_div_iff₀ hd).mp (hv.trans (min_le_right ..)))
  rw [mul_add,mul_left_comm r t]
  exact add_le_add (mul_le_of_le_one_left ha hc) (mul_le_mul_of_nonneg_left hl ht.le)

theorem rays' {A : Set (Space (n+1))} (hv : Convex ℝ A)
    (hx : x∈fan A) (hne : x≠0) : ∃ y∈A, ∃ r∈Icc (0:ℝ) 1, r • y=x := by
  by_cases hh : A.Nonempty
  · exact rays hv hh hx
  rw [not_nonempty_iff_eq_empty.mp hh,fan,insert_empty_eq,convexHull_singleton,
    mem_singleton_iff] at hx
  exact (hne hx).elim

end Planar.BDW
