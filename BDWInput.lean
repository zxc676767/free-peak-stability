import BDWMeasure
import BDWFirst
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


omit [Fintype ι] in
theorem sandwich (hf : Facets K l h m) (hp : PR.Solid P)
    (hg : ∀ i,g i=supVal P (l i)) :
    ∃ a : ι → ℝ, (∀ i,a i≤g i) ∧ ∀ t>0,
      body l h a t ⊆ K+t • P ∧ (∀ i, body l h (loose a g i) t ⊆ K+t • P) ∧
      K+t • P ⊆ body l h g t := by
  let a := fun i => -supVal P (-(l i))
  have hl (i) (z) (hz : z∈P) : a i ≤ l i z := by
    have hh := sup_mem hp hz (-(l i))
    change -(l i z) ≤ _ at hh
    exact neg_le.mp hh
  have hu (i) (z) (hz : z∈P) : l i z ≤ g i := (sup_mem hp hz _).trans_eq (hg i).symm
  obtain ⟨p,hp'⟩ := hp.nonempty
  refine ⟨a,fun i => (hl i p hp').trans (hu i p hp'),?_⟩
  intro t ht
  have aux (z) (hz : z∈P) (b : ι → ℝ) (hb : ∀ i,b i ≤ l i z) :
      body l h b t ⊆ K+t • P := by
    intro x hx
    refine ⟨x-t • z,(hf.1 _).mpr ?_,_,Set.smul_mem_smul_set hz,sub_add_cancel ..⟩
    intro i
    rw [map_sub,map_smul,smul_eq_mul,sub_le_iff_le_add]
    exact (hx i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb i) ht.le))
  refine ⟨aux p hp' a (fun i => hl i p hp'),?_,?_⟩
  · intro i
    obtain ⟨z,hz,he,_⟩ := sup_bound hp (l i)
    apply aux z hz
    intro j
    by_cases h' : j=i
    · subst j
      simpa only [loose,if_pos rfl] using ((hg i).trans he).le
    simpa only [loose,if_neg h'] using hl j z hz
  rintro _ ⟨x,hx,_,⟨z,hz,rfl⟩,rfl⟩
  exact NI.add_mem ((hf.1 x).mp hx) (show z∈cell l g from fun i => hu i z hz) ht.le

theorem side (hk : IsCompact K) (hf : Facets K l h m)
    (ha : ∀ i,a i≤g i) (i : ι) :
    Tendsto (fun t => volume.real (body l h (loose a g i) t \ body l h a t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (m i*g i-m i*a i)) := by
  have he : (∑ j,m j*loose a g i j)-(∑ j,m j*a j) = m i*g i-m i*a i := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [loose]
    · intro j _ hj; simp [loose,hj]
    simp
  rw [←he]
  refine subtract (first hk hf _) (first hk hf _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨compact hk hf _ _,compact hk hf _ _,enlarge ?_ (show 0<t from ht).le⟩
  intro j
  unfold loose
  split
  · subst j;exact ha i
  exact le_rfl

end Planar.BDW
