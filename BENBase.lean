import BEMFacet
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}

def SupportDiff (f : Dual (m+2) → ℝ) : Prop :=
  ∃ A B : Set (Space (m+2)), PR.Solid A ∧ PR.Solid B ∧
    ∀ p, f p = supVal B p - supVal A p

theorem SupportDiff.neg (h : SupportDiff f) : SupportDiff (fun p => -f p) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  exact ⟨B,A,hb,ha,fun p => by dsimp only; rw [he,neg_sub]⟩

theorem SupportDiff.add (h : SupportDiff f) (h' : SupportDiff g) :
    SupportDiff (fun p => f p + g p) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  obtain ⟨C,D,hc,hd,hg⟩ := h'
  exact ⟨A+C,B+D,sum_solid ha hc,sum_solid hb hd,fun p => by
    dsimp only; rw [he,hg,sum_read ha hc,sum_read hb hd];ring⟩

theorem SupportDiff.max (h : SupportDiff f) (h' : SupportDiff g) :
    SupportDiff (fun p => max (f p) (g p)) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  obtain ⟨C,D,hc,hd,hg⟩ := h'
  have hu := sum_solid hb hc
  have hv := sum_solid ha hd
  refine ⟨A+C,YK.upper (B+C) (A+D),sum_solid ha hc,YK.solid hu hv,fun p => ?_⟩
  dsimp only; rw [he,hg,YK.sup_upper hu hv,sum_read ha hc,sum_read hb hc,sum_read ha hd,←max_sub_sub_right]
  congr 1 <;> ring

theorem SupportDiff.min (h : SupportDiff f) (h' : SupportDiff g) :
    SupportDiff (fun p => min (f p) (g p)) := by
  have he (x y : ℝ) : -Max.max (-x) (-y)=Min.min x y := by
    rcases le_total x y with h|h
    · rw [max_eq_left (neg_le_neg h),neg_neg,min_eq_left h]
    rw [max_eq_right (neg_le_neg h),neg_neg,min_eq_right h]
  simpa only [he] using (h.neg.max h'.neg).neg

theorem zero (hk : PR.Solid K) : SupportDiff (fun _ : Dual (m+2) => 0) :=
  ⟨K,K,hk,hk,fun _ => (sub_self _).symm⟩

theorem const (hk : PR.Solid K) (r : ℝ) : SupportDiff (fun p => r*supVal K p) := by
  let a := |r|+1
  have hu : 0<a := by unfold a; positivity
  have hv : 0<a+r := by unfold a; linarith only [neg_le_abs r]
  exact ⟨a • K,(a+r) • K,solid_scaled hk hu,solid_scaled hk hv,fun p => by
    rw [sup_scaled hk hu,sup_scaled hk hv];ring⟩

theorem point (hk : PR.Solid K) (x : Space (m+2)) :
    SupportDiff (fun p => p x) :=
  ⟨NJ.center K x,K,OP.center_body hk x,hk,fun p => by rw [OP.center_sup hk];ring⟩

end Planar.BEN
