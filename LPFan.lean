import LPSupport

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

/-- A planar measure in the two vertical charts plus the two horizontal normals.
The common width is vertical balance. The nonnegative end heights are the masses
of the two horizontal normals. -/
structure Fan (μ : Measure Ω) where
  U : Chain μ
  D : Chain μ
  balance : U.width = D.width
  left : 0 ≤ U.c + D.c
  right : 0 ≤ U.tip + D.tip

namespace Fan

variable (F : Fan μ)

def body : Set E := {w | w.1 ∈ Icc (0:ℝ) F.U.width ∧
  (∀ p, w.2 - p*w.1 ≤ F.U.y p - p*F.U.x p) ∧
  (∀ p, -w.2 - p*w.1 ≤ F.D.y p - p*F.D.x p)}

def trace : Trace :=
  (fun p => (F.U.x p,F.U.y p),fun p => (F.D.x p,-F.D.y p))

theorem selects : Selects F.body F.trace := by
  constructor
  · intro q
    refine ⟨⟨F.U.x_range q,fun p => F.U.best p q,?_⟩,fun _ h => h.2.1 q⟩
    exact F.U.cross F.D F.balance F.left F.right q
  intro q
  refine ⟨⟨F.balance.symm ▸ F.D.x_range q,?_,?_⟩,?_⟩
  · exact F.D.cross F.U F.balance.symm (by rw [add_comm];exact F.left)
      (by rw [add_comm];exact F.right) q
  · intro p
    change - -F.D.y q - p*F.D.x q ≤ _
    rw [neg_neg]
    exact F.D.best p q
  intro w hw
  change -w.2 - q*w.1 ≤ - -F.D.y q - q*F.D.x q
  rw [neg_neg]
  exact hw.2.2 q

theorem convex : Convex ℝ F.body := by
  intro x hx y hy a b ha hb he
  refine ⟨(convex_Icc _ _) hx.1 hy.1 ha hb he,?_,?_⟩
  · intro p
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hx.2.1 p) ha,mul_le_mul_of_nonneg_left
      (hy.2.1 p) hb,congrArg (fun z => z*(F.U.y p - p*F.U.x p)) he]
  intro p
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx.2.2 p) ha,mul_le_mul_of_nonneg_left
    (hy.2.2 p) hb,congrArg (fun z => z*(F.D.y p - p*F.D.x p)) he]

theorem closed : IsClosed F.body := by
  unfold body
  simp only [setOf_and,setOf_forall]
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const)))

theorem valid : Body F.body := by
  refine ⟨?_,F.convex,⟨_,(F.selects.1 0).1⟩⟩
  refine (isCompact_Icc (a:=(0,-F.D.y 0)) (b:=(F.U.width,F.U.y 0))).of_isClosed_subset
    F.closed ?_
  intro w hw
  exact ⟨⟨hw.1.1,by change -F.D.y 0 ≤ w.2;linarith only [hw.2.2 0]⟩,
    ⟨hw.1.2,by change w.2 ≤ F.U.y 0;linarith only [hw.2.1 0]⟩⟩
end Fan

end Planar.LP
