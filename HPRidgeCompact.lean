import HPRidgeFacets
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

namespace Facets
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Facets ι κ V)

def linearTest : (ι → ℝ) →ₗ[ℝ] ((ι → ℝ) →ₗ[ℝ] ℝ) where
  toFun := D.test 0
  map_add' X Y := by
    apply LinearMap.ext
    intro W
    change (∑ i, D.m i*(X i+Y i-0)*W i)/D.vol =
      (∑ i, D.m i*(X i-0)*W i)/D.vol+(∑ i, D.m i*(Y i-0)*W i)/D.vol
    simp only [sub_zero,mul_add,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' t X := by
    apply LinearMap.ext
    intro W
    change (∑ i, D.m i*(t*X i-0)*W i)/D.vol =
      t*((∑ i, D.m i*(X i-0)*W i)/D.vol)
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

variable {D} {A : Form (ι → ℝ)} {α l u : ι → ℝ}

theorem Laws.continuousOn (H : D.Laws A) {S : Set (ι → ℝ)}
    (hs : ∀ β ∈ S, D.Balance c β) : ContinuousOn (D.value c) S := by
  let B := A.ridge D.h
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  let T := G.comp D.linearTest
  let f := fun β : ι → ℝ => T (β - fun _ => c)
  have hf : Continuous f := T.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)
  let F := fun β : ι → ℝ => Real.sqrt ((∑ i, D.m i*(β i-c)*f β i)/D.vol)
  have hF : Continuous F := by
    unfold F
    fun_prop
  refine hF.continuousOn.congr ?_
  intro β hb
  obtain ⟨P,hp,_⟩ := H.optimal (hs β hb)
  have hp' : D.test c β = B P := by
    apply LinearMap.ext
    intro W
    rw [hp,A.ridge_symm]
  have hp'' : D.linearTest (β - fun _ => c) = D.test c β := by
    apply LinearMap.ext
    intro W
    simp [linearTest,test]
  have hfg : B (f β) = D.test c β := by
    change B (G (D.linearTest (β - fun _ => c))) = _
    rw [hp'',hp']
    have he := LinearMap.congr_fun hG (B.rangeRestrict P)
    change G (B P) = _ at he
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (B.rangeRestrict P))
  have he (W : ι → ℝ) : D.test c β W=A.ridge D.h W (f β) := by
    rw [← hfg,A.ridge_symm]
  have hv : D.ratio c β = A.ratio D.h (D.test c β) := by ext W; rw [ratio,Form.ratio,H.energy]
  have hs' : D.value c β = A.score D.h (D.test c β) := by simp_rw [value,hv,Form.score,H.energy]
  rw [hs',A.score_eq H.unit he,← he]
  rfl

def region (D : Facets ι κ V) (c : ℝ) (l u : ι → ℝ) :=
  {β ∈ Set.Icc l u | D.Balance c β}

theorem compact_region (D : Facets ι κ V) (c : ℝ) (l u : ι → ℝ) :
    IsCompact (D.region c l u) := by
  apply isCompact_Icc.inter_right
  have he : {β | D.Balance c β} =
      {β : ι → ℝ | (∑ i, D.m i*D.h i*β i)=(D.n:ℝ)*D.vol*c} ∩
      ⋂ z : V, {β : ι → ℝ | (∑ i, D.m i*β i*D.normal i z)=0} := by
    ext β
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.faces,h.normal⟩, fun h => ⟨h.1,h.2⟩⟩
  change IsClosed {β | D.Balance c β}
  rw [he]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const)

end Facets
end Planar.HP
