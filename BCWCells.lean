import BCWProbe
import BCFResult
import BCLBase
import BBWPatches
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


def cell (w : Patch K l) (h : ℝ) := if h=0 then fan w.region else w.region

def weight (w : Patch K l) (h : ℝ) :=
  if h=0 then volume.real (BCH.shadow w)/w.z else volume.real w.F/w.z

theorem weight_ge (w : Patch K l) (h : ℝ) : volume.real w.F/w.z ≤ weight w h := by
  unfold weight
  split
  · exact div_le_div_of_nonneg_right (BCH.shadow_bound w) w.hz.le
  exact le_rfl

omit [Fintype ι] in
theorem separate (ha : ∀ i, v i o<h i) (hn : ∀ i, 0≤h i)
    (w : ∀ i, Patch K (v i)) (hw : ∀ i, (w i).region⊆BCF.zone v h o i) :
    ∀ i j, i≠j → ∀ x∈cell (w i) (h i), x∈cell (w j) (h j) → x=0 := by
  have hh (i : ι) (x) (hx : x∈cell (w i) (h i)) (hne : x≠0) : x∈BCF.zone v h o i := by
    unfold cell at hx
    split at hx
    · rename_i hi
      obtain ⟨_,hv,hq⟩ := properties (w i)
      obtain ⟨y,hy,t,ht,rfl⟩ := rays hv ⟨_,hq⟩ hx
      have ht' := ht.1.lt_of_ne (fun he => hne (by rw [←he,zero_smul]))
      exact BCF.zone_contract ha hn hi (hw i hy) ⟨ht',ht.2⟩
    exact hw i hx
  intro i j hij x hi hj
  by_contra h'
  exact Set.disjoint_left.mp (BCF.zone_disjoint v h o hij) (hh i x hi h') (hh j x hj h')

theorem mono (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, m i ≤ z₀ i) :
    BCL.bill s v h g m c β x ≤ BCL.bill s v h g z₀ c β x := by
  rw [BCL.bill_cost,BCL.bill_cost]
  obtain ⟨hp,hn'⟩ := BCL.prices hn hs hc
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i)
    (add_nonneg (mul_nonneg (le_max_right _ _) hp) (mul_nonneg (le_max_right _ _) (hn' _)))

end Planar.BCW
