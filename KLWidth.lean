import KLSupport
import KLFace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

theorem Face.range_eq (P : Face A Y) : Icc P.l P.r=Prod.fst '' A := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w,hw,he,_⟩ := P.att x hx
    exact ⟨w,hw,he⟩
  rintro _ ⟨w,hw,rfl⟩
  exact P.support _ hw

variable (P : Face A up) (Q : Face A down)

theorem section_length (hx : x∈Icc P.l P.r) :
    P.F x+Q.F x=KG.length A x := by
  have hx' := hx
  rw [P.range_eq] at hx'
  obtain ⟨l,u,hu,he⟩ := KG.vertical P.compact P.convex hx'
  have hEq : Prod.mk x ⁻¹' A=Icc l u := Set.ext he
  have htop : P.F x=u := by
    obtain ⟨⟨a,b⟩,hw,h₁,h₂⟩ := P.att x hx
    change a=x at h₁
    subst a
    change b=P.F x at h₂
    exact le_antisymm (h₂.ge.trans (((he b).mp hw).2))
      (P.bound (x,u) ((he u).mpr ⟨hu,le_rfl⟩))
  have hbot : Q.F x= -l := by
    obtain ⟨⟨a,b⟩,hw,h₁,h₂⟩ := Q.att x (Q.range_eq.symm ▸ hx')
    change a=x at h₁
    subst a
    change -b=Q.F x at h₂
    exact le_antisymm (h₂.ge.trans (neg_le_neg (((he b).mp hw).1)))
      (Q.bound (x,l) ((he l).mpr ⟨le_rfl,hu⟩))
  rw [htop,hbot,KG.length,hEq,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu)]
  ring

theorem area_pair : P.area+Q.area=volume.real A := by
  have hout (x : ℝ) (hx : x∉Prod.fst '' A) : KG.length A x=0 := by
    have he : Prod.mk x ⁻¹' A=∅ := Set.eq_empty_of_forall_not_mem
      (fun y hy => hx ⟨(x,y),hy,rfl⟩)
    rw [KG.length,he,measureReal_empty]
  have hp := P.integrable
  have hq := Q.integrable
  rw [P.range_eq] at hp
  rw [Q.range_eq] at hq
  have h : EqOn (fun x => P.F x+Q.F x) (KG.length A) (Prod.fst '' A) :=
    fun x hx => section_length P Q (P.range_eq.symm ▸ hx)
  unfold Face.area
  rw [intervalIntegral.integral_of_le P.lr,intervalIntegral.integral_of_le Q.lr,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,P.range_eq,Q.range_eq,
    ← integral_add hp.integrable hq.integrable,setIntegral_congr_fun
      (P.compact.image continuous_fst).measurableSet h,setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact (area_fubini P.compact.measurableSet P.compact.measure_lt_top.ne).2

end Planar.KL
