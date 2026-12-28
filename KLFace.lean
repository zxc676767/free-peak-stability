import KLBase
import KGMix

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

def up := LinearMap.snd ℝ ℝ ℝ
def down := -up

variable (P : KG.Profile A)

def coord (x : ℝ) := (x-P.left)/P.width

theorem coord_eq (x : ℝ) : P.left+P.width*coord P x=x := by
  rw [coord,mul_div_cancel₀ _ P.pos.ne',add_sub_cancel]

theorem coord_in (hx : x∈Icc P.left (P.left+P.width)) : coord P x∈Icc (0:ℝ) 1 :=
  (KG.in_range P.pos _ _).mp (by rwa [coord_eq])

theorem slice_at (hx : x∈Icc P.left (P.left+P.width)) (y : ℝ) :
    (x,y)∈A ↔ y∈Icc (-P.lo (coord P x)) (P.hi (coord P x)) := by
  have h := P.slice _ (coord_in P hx) y
  rwa [coord_eq] at h

def upper : Face A up where
  l := P.left
  r := P.left+P.width
  F := P.hi ∘ coord P
  meas := P.measHi.comp (by unfold coord;fun_prop)
  convex := P.convex
  compact := P.compact
  nonempty := ⟨_,P.first⟩
  support := P.support
  bound := fun w hw => ((slice_at P (P.support w hw) w.2).mp hw).2
  att := fun x hx => ⟨(x,_),(slice_at P hx _).mpr ⟨P.edge _ (coord_in P hx),le_rfl⟩,rfl,rfl⟩

def lower : Face A down where
  l := P.left
  r := P.left+P.width
  F := P.lo ∘ coord P
  meas := P.measLo.comp (by unfold coord;fun_prop)
  convex := P.convex
  compact := P.compact
  nonempty := ⟨_,P.first⟩
  support := P.support
  bound := by
    intro w hw
    change -w.2 ≤ P.lo (coord P w.1)
    linarith only [((slice_at P (P.support w hw) w.2).mp hw).1]
  att := fun x hx => ⟨(x,_),(slice_at P hx _).mpr ⟨le_rfl,P.edge _ (coord_in P hx)⟩,rfl,neg_neg _⟩

theorem area_both : (upper P).area+(lower P).area=volume.real A := by
  have he (x : ℝ) (hx : x∈Icc P.left (P.left+P.width)) :
      (upper P).F x + (lower P).F x = KG.length A x := by
    have hx' : Prod.mk x ⁻¹' A = Icc (-P.lo (coord P x)) (P.hi (coord P x)) :=
      Set.ext (slice_at P hx)
    rw [KG.length,hx',Real.volume_real_Icc,max_eq_left
      (sub_nonneg.mpr (P.edge _ (coord_in P hx))),sub_neg_eq_add]
    rfl
  have hout (x : ℝ) (hx : x∉Icc P.left (P.left+P.width)) : KG.length A x=0 := by
    have he' : Prod.mk x ⁻¹' A=∅ := Set.eq_empty_of_forall_not_mem
      (fun y hy => hx (P.support (x,y) hy))
    rw [KG.length,he',measureReal_empty]
  unfold Face.area
  rw [intervalIntegral.integral_of_le (upper P).lr,intervalIntegral.integral_of_le (lower P).lr,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  change (∫ x in Icc P.left (P.left+P.width), (upper P).F x)+
    (∫ x in Icc P.left (P.left+P.width), (lower P).F x) = _
  have hu : IntegrableOn (upper P).F (Icc P.left (P.left+P.width)) := (upper P).integrable
  have hl : IntegrableOn (lower P).F (Icc P.left (P.left+P.width)) := (lower P).integrable
  rw [← integral_add hu.integrable hl.integrable,
    setIntegral_congr_fun measurableSet_Icc he,setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact (area_fubini P.compact.measurableSet P.compact.measure_lt_top.ne).2

end Planar.KL
