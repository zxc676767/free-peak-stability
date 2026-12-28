import BBCBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


theorem mid_read (ha : PR.Solid A) (hb : PR.Solid B) (p : Dual (m+2)) :
    supVal (OQ.mid A B) p=(supVal A p+supVal B p)/2 := by
  rw [OQ.mid,support ha hb (by constructor <;> norm_num)]
  ring

theorem parallelogram (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hd : PR.Solid D)
    (he : ∀ p, supVal A p+supVal D p=supVal B p+supVal C p) :
    quadratic K A D + quadratic K B C = 2*(quadratic K A B + quadratic K A C) := by
  have h₁ := (invariant hk ha hb hc hd (fun p => by linarith only [he p])).2
  have h₂ := (invariant hk ha hc (middle ha hb) (middle hc hd) (fun p => by
    rw [mid_read ha hb,mid_read hc hd]
    linarith only [he p])).2
  have h₃ : OQ.mid A D=OQ.mid B C := eq_support (middle ha hd) (middle hb hc) (fun p => by
    rw [mid_read ha hd,mid_read hb hc,he])
  have h₄ : OQ.mid (OQ.mid A B) (OQ.mid C D)=OQ.mid B C :=
    eq_support (middle (middle ha hb) (middle hc hd)) (middle hb hc) (fun p => by
      rw [mid_read (middle ha hb) (middle hc hd),mid_read ha hb,mid_read hc hd,mid_read hb hc]
      linarith only [he p])
  unfold quadratic at *
  rw [h₄] at h₂
  rw [h₃]
  linarith only [h₁,h₂]

theorem sum_solid (ha : PR.Solid A) (hb : PR.Solid B) : PR.Solid (A+B) := by
  simpa only [one_smul] using ON.solid_mix ha hb 1 zero_lt_one

theorem sum_read (ha : PR.Solid A) (hb : PR.Solid B) (p : Dual (m+2)) :
    supVal (A+B) p=supVal A p+supVal B p := by
  simpa only [one_smul,one_mul] using OU.layer_support ha hb zero_le_one zero_lt_one p

theorem Q_symm (K : Set (Space (m+2))) (ha : PR.Solid A) (hb : PR.Solid B) : Q K A B=Q K B A := by
  have he : OQ.mid A B=OQ.mid B A := eq_support (middle ha hb) (middle hb ha) (fun p => by
    rw [mid_read ha hb,mid_read hb ha,add_comm])
  rw [Q,Q,OQ.linear,OQ.linear,quadratic,quadratic,he]
  ring

end Planar.BBC