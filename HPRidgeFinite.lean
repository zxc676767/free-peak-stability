import HPRidgeVertex

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

namespace Facets
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Facets ι κ V)

variable {D} {x y l u : ι → ℝ}

theorem Balance.line (hx : D.Balance c x) (hy : D.Balance c y) (t : ℝ) :
    D.Balance c (fun i => x i+t*(y i-x i)) := by
  constructor
  · have h (i : ι) : D.m i*D.h i*(x i+t*(y i-x i)) =
        D.m i*D.h i*x i+t*(D.m i*D.h i*y i-D.m i*D.h i*x i) := by ring
    simp_rw [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hx.faces,hy.faces]
    ring
  intro z
  have h (i : ι) : D.m i*(x i+t*(y i-x i))*D.normal i z =
      D.m i*x i*D.normal i z+t*(D.m i*y i*D.normal i z-D.m i*x i*D.normal i z) := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hx.normal,hy.normal]
  ring

theorem vertex_unique (hx : vertex (D.region c l u) x) (hy : y ∈ D.region c l u)
    (h : ∀ i, x i=l i ∨ x i=u i → y i=x i) : y=x := by
  let z := fun (t : ℝ) i => x i+t*(y i-x i)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, l i≤z t i ∧ z t i≤u i := by
    refine eventually_all.mpr ?_
    intro i
    by_cases hi : x i=l i ∨ x i=u i
    · exact Eventually.of_forall (fun t => by simp [z,h i hi,hx.1.1.1 i,hx.1.1.2 i])
    have hl : l i < x i := lt_of_le_of_ne (hx.1.1.1 i) (fun he => hi (.inl he.symm))
    have hu : x i < u i := lt_of_le_of_ne (hx.1.1.2 i) (fun he => hi (.inr he))
    have ht : Continuous (fun t => z t i) := by dsimp [z]; fun_prop
    have hv : z 0 i ∈ Set.Ioo (l i) (u i) := by simpa [z] using And.intro hl hu
    exact (ht.continuousAt.eventually (isOpen_Ioo.eventually_mem hv)).mono
      (fun _ h => ⟨h.1.le,h.2.le⟩)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), z t ∈ D.region c l u :=
    he.mono fun t ht => ⟨⟨fun i => (ht i).1,fun i => (ht i).2⟩,hx.1.2.line hy.2 t⟩
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  obtain ⟨t,⟨ht,hmt⟩,ht0⟩ := ((hs.and (hn.eventually hs)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  have heq := hx.2 _ ht _ hmt (by intro i; dsimp [z];ring)
  funext i
  have hi := congrFun heq i
  dsimp [z] at hi
  apply mul_left_cancel₀ (show (0:ℝ)<t from ht0).ne'
  linarith only [hi]

theorem vertices_finite (D : Facets ι κ V) (c : ℝ) (l u : ι → ℝ) :
    {x | vertex (D.region c l u) x}.Finite := by
  let f := fun x : ι → ℝ => ({i | x i=l i}, {i | x i=u i})
  refine (Set.toFinite (f '' _)).of_finite_image ?_
  intro x hx y hy he
  apply Eq.symm
  apply vertex_unique hx hy.1
  intro i hi
  rcases hi with hi|hi
  · have ha : i ∈ (f x).1 := hi
    rw [he] at ha
    exact (show y i=l i from ha).trans hi.symm
  have ha : i ∈ (f x).2 := hi
  rw [he] at ha
  exact (show y i=u i from ha).trans hi.symm
end Facets
end Planar.HP
