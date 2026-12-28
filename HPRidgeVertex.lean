import HPRidgeCompact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

namespace Facets
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Facets ι κ V)

variable {D} {A : Form (ι → ℝ)} {α β γ l u : ι → ℝ}

theorem Laws.mid (H : D.Laws A) (hb : D.Balance c β) (hg : D.Balance c γ)
    (hm : ∀ i, 2*α i=β i+γ i) :
    2*D.value c α ≤ D.value c β+D.value c γ := by
  have he : D.test c α=(1/2:ℝ) • D.test c β + (1/2:ℝ) • D.test c γ := by
    apply LinearMap.ext
    intro W
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show α i=(β i+γ i)/2 by linarith only [hm i]]
    ring
  have hs (X : ι → ℝ) : D.value c X = A.score D.h (D.test c X) := by
    have ht : D.ratio c X=A.ratio D.h (D.test c X) := by ext W; rw [ratio,Form.ratio,H.energy]
    simp_rw [value,ht,Form.score,H.energy]
  rw [hs,hs,hs,he]
  have hd := (A.convex H.unit).2 (H.valid hb) (H.valid hg) 
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hd
  linarith only [hd]

def vertex (S : Set (ι → ℝ)) (x : ι → ℝ) :=
  x ∈ S ∧ ∀ y ∈ S, ∀ z ∈ S, (∀ i, 2*x i=y i+z i) → y=z

theorem Laws.vertex_max (H : D.Laws A) (hne : (D.region c l u).Nonempty) :
    ∃ x, vertex (D.region c l u) x ∧ ∀ y ∈ D.region c l u, D.value c y ≤ D.value c x := by
  let S := D.region c l u
  have hc : IsCompact S := D.compact_region c l u
  have hv : ContinuousOn (D.value c) S := H.continuousOn fun _ h => h.2
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hne hv
  let T := {y ∈ S | D.value c y = D.value c x}
  have ht : IsCompact T := hc.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed hc.isClosed (isClosed_singleton (x := D.value c x)))
    (fun _ h => h.1)
  let f := fun y : ι → ℝ => ∑ i, (y i)^2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha,hh⟩ := ht.exists_isMaxOn ⟨x,hx,rfl⟩ hf.continuousOn
  refine ⟨a,⟨ha.1,?_⟩,fun y hy => (hm hy).trans ha.2.ge⟩
  intro y hy z hz he
  have hm' := H.mid hy.2 hz.2 he
  have hmz : D.value c z ≤ D.value c x := hm hz
  have hmy : D.value c y ≤ D.value c x := hm hy
  have hma : D.value c a = D.value c x := ha.2
  have hay : D.value c y=D.value c x := by linarith only [hmz,hmy,hma,hm']
  have haz : D.value c z=D.value c x := by linarith only [hmz,hmy,hma,hm']
  have hy' : f y ≤ f a := hh (show y ∈ T from ⟨hy,hay⟩)
  have hz' : f z ≤ f a := hh (show z ∈ T from ⟨hz,haz⟩)
  have hid : (∑ i, (y i-z i)^2) = 2*f y+2*f z-4*f a := by
    simp only [f,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show a i=(y i+z i)/2 by linarith only [he i]]
    ring
  funext i
  have hle : (y i-z i)^2 ≤ ∑ j, (y j-z j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j-z j)) (Finset.mem_univ i)
  nlinarith only [hy',hz',hid,hle,sq_nonneg (y i-z i)]
end Facets
end Planar.HP
