import OUQuadratic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}

theorem invariant (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hd : PR.Solid D)
    (h : ∀ p, supVal B p - supVal A p = supVal D p - supVal C p) :
    OQ.linear K A B = OQ.linear K C D ∧ quadratic K A B = quadratic K C D := by
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  have ht (j : ℕ) : (fun _ : ℕ => (1/2:ℝ)) j ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hp := fun j => (shrink_in j).1
  have he {X Y : Set (Space (m+2))} (hx : PR.Solid X) (hy : PR.Solid Y)
      (hh : ∀ p, supVal B p - supVal A p = supVal Y p - supVal X p) :=
    variation_limit hk hx hy (fun j => stable hk ha (hi j)) (fun j => stable hk hb (hi j))
      (fun _ => hx) (fun _ => hy) (collapse hk ha hi shrink_lim) (collapse hk hb hi shrink_lim)
      (constant_near _) (constant_near _) hp (fun j p => by
        rw [support hk hb (hi j),support hk ha (hi j),←hh]
        ring) ht
  have h₁ := he ha hb (fun _ => rfl)
  have h₂ := he hc hd h
  exact ⟨tendsto_nhds_unique h₁.1 h₂.1,tendsto_nhds_unique h₁.2 h₂.2⟩

def M (K A B : Set (Space (m+2))) := OQ.linear K A B / (((m+2:ℕ):ℝ)*volume.real K)

theorem shift_right (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (ht : 0<k)
    (h : ∀ p, supVal C p = supVal B p + k * supVal K p) :
    M K A C = M K A B + k ∧ Q K A C = Q K A B := by
  have hx := OU.homothetic_path (s:=k) (r:=1) hk hb hc
    (by linarith) zero_le_one (fun p => by rw [h];ring)
  have hy := OU.homothetic_path (s:=k/2) (r:=1) hk (middle ha hb) (middle ha hc)
    (by linarith) zero_le_one (fun p => by
      have ht : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
      rw [OQ.mid,OQ.mid,support ha hc ht,support ha hb ht,h]
      ring)
  obtain ⟨h₁,h₂⟩ := OU.reparam hx.1 hx.2
  have h₃ := (OU.reparam hy.1 hy.2).2
  have h₄ : (path K (OQ.mid A B)).derivative.eval 0 -
      (path K A).derivative.eval 0 = (path K B).derivative.eval 0 -
      (path K (OQ.mid A B)).derivative.eval 0 :=
    (invariant hk ha (middle ha hb) (middle ha hb) hb (fun p => by
      rw [OQ.mid,support ha hb (by constructor <;> norm_num)]
      ring)).1
  have hv := hk.pos
  have h₅ : 2 * (path K (OQ.mid A B)).derivative.eval 0 =
      (path K A).derivative.eval 0 + (path K B).derivative.eval 0 := by linarith only [h₄]
  constructor
  · rw [M,M,OQ.linear,OQ.linear,h₁,OQ.start hk hb]
    field_simp
    ring
  rw [Q,Q,OQ.linear,OQ.linear,quadratic,quadratic,h₁,h₂,h₃,OQ.start hk hb,
    OQ.start hk (middle ha hb),show (path K (OQ.mid A B)).derivative.eval 0 =
      ((path K A).derivative.eval 0 + (path K B).derivative.eval 0)/2 by linarith only [h₅]]
  field_simp
  ring
end Planar.BBC