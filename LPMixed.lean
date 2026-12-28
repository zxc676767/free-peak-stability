import LPCross
import LPEnds
import LPFan

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

def payment (D : Chain μ) (A : Set E) (Y : E →ₗ[ℝ] ℝ) :=
  D.tip*right A - D.c*left A + ∫ ω, D.density A Y ω ∂μ

theorem Chain.payment_limit (D : Chain μ) (hA : Body A) (h : Exposed A Y X)
    {Z : ℝ → E} (hx : ∀ p, (Z p).1=D.x p) (hy : ∀ p, Y (Z p)=D.y p) :
    Tendsto (fun n => approxArea Y (X+Z) n - approxArea Y X n - approxArea Y Z n)
      atTop (𝓝 (payment D A Y)) := by
  obtain ⟨P⟩ := face_exists hA.compact hA.convex hA.nonempty Y
  obtain ⟨hl,hr⟩ := extremes P h
  have hi := D.int hA Y
  have hp : Tendsto (fun n : ℕ => D.prim A Y X (-(n:ℝ)) - D.prim A Y X n) atTop
      (𝓝 (payment D A Y)) := by
    have ht := ((D.y_neg.mul hr).add (D.tail_neg hi)).sub
      ((D.y_pos.mul hl).add (D.tail_pos hi))
    rw [add_zero,add_sub_right_comm] at ht
    exact ht
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hu := hp.add ((ht.mul_const (P.r-P.l)).mul_const D.width)
  rw [zero_mul,zero_mul,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_nonneg.mp (D.estimate P h hx hy n hn).1
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact sub_le_iff_le_add'.mp (D.estimate P h hx hy n hn).2

def Fan.act (F : Fan μ) (A : Set E) :=
  (F.U.tip+F.D.tip)*LP.right A - (F.U.c+F.D.c)*LP.left A +
    (∫ ω, F.U.density A up ω ∂μ) + ∫ ω, F.D.density A down ω ∂μ

/-- The body realizes the prescribed surface functional, tested on all compact convex sets. -/
theorem Fan.mixed (F : Fan μ) (hA : Body A) :
    2*KL.mixed A F.body = F.act A := by
  obtain ⟨W,hW⟩ := hA.selects
  have hs := (sample_limit (hA.add F.valid) (hW.add F.selects)).sub (sample_limit hA hW)
  have ht := hs.sub (sample_limit F.valid F.selects)
  have h₁ := F.U.payment_limit hA hW.1 (Z:=F.trace.1) (fun _ => rfl) (fun _ => rfl)
  have h₂ := F.D.payment_limit hA hW.2 (Z:=F.trace.2) (fun _ => rfl)
    (fun p => show - -F.D.y p = _ by rw [neg_neg])
  have he : volume.real (A+F.body)-volume.real A-volume.real F.body =
      payment F.U A up + payment F.D A down := by
    apply tendsto_nhds_unique ht
    refine (h₁.add h₂).congr' (Eventually.of_forall ?_)
    intro n
    simp only [sample,Prod.fst_add,Prod.snd_add]
    ring
  rw [KL.mixed,he,act,payment,payment]
  ring

end Planar.LP
