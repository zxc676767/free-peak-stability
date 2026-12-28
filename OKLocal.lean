import OKContinuous

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}

def rel (s a u : ℝ) := (1-(u+1)*a)/(FG.J 2 s 0/FG.J 1 s 0)
def bot (s a b u : ℝ) := min b (rel s a u / (u+1))
def top (s a b u : ℝ) := rel s a u-u*bot s a b u
def out (s b d u : ℝ) := max d (rel s b u)
def lean (s b d u : ℝ) := 2*(out s b d u-rel s b u)

theorem rel_mul (hs : 0<1+2*s) (u a : ℝ) :
    rel s a u * (FG.J 2 s 0/FG.J 1 s 0) = 1-(u+1)*a :=
  div_mul_cancel₀ _ (div_pos (J2_pos hs) (J1_pos hs)).ne'

theorem ordinary_fix (hs : 0<1+2*s) (hu : 0<u) (hb : b≤d) (h : Balance s u a b d) :
    bot s a b u = b ∧ top s a b u = d := by
  have he : rel s a u = u*b+d := by
    rw [rel,div_eq_iff (div_pos (J2_pos hs) (J1_pos hs)).ne']
    unfold Balance lin at h
    linarith only [h]
  have h₁ : bot s a b u=b := min_eq_left ((le_div_iff₀ (by positivity : 0<u+1)).mpr
    (by rw [he];linarith only [hb]))
  exact ⟨h₁,by rw [top,h₁,he];ring⟩

theorem wall_fix (hs : 0<1+2*s) (he : 0≤e) (h : Balance₂ s u b d e) :
    out s b d u=d ∧ lean s b d u=e := by
  have h₁ : rel s b u = d-e/2 := (div_eq_iff
    (div_pos (J2_pos hs) (J1_pos hs)).ne').mpr h
  have h₂ : out s b d u=d := max_eq_left (by rw [h₁];linarith only [he])
  exact ⟨h₂,by rw [lean,h₂,h₁];ring⟩

theorem ordinary_ok (hs : 0<1+2*s) (hu : 0<u) (a b : ℝ) :
    bot s a b u ≤ top s a b u ∧ Balance s u a (bot s a b u) (top s a b u) := by
  have h : bot s a b u≤rel s a u/(u+1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0<u+1)] at h
  unfold Balance lin top
  exact ⟨by linarith only [h],by linarith only [rel_mul hs u a]⟩

theorem wall_ok (hs : 0<1+2*s) (hd : 0≤d) (u b : ℝ) :
    0≤out s b d u ∧ 0≤lean s b d u ∧ Balance₂ s u b (out s b d u) (lean s b d u) := by
  have h : rel s b u ≤ out s b d u := le_max_right _ _
  refine ⟨hd.trans (le_max_left _ _),by unfold lean;linarith only [h],?_⟩
  unfold Balance₂ lean
  linarith only [rel_mul hs u b]

theorem local_cont (hs : 0<1+2*s) (hu : 0<u) (a b : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => factor s q.1 a (bot s a b q.1) (top s a b q.1) q.2) (u,0) := by
  have hb : ContinuousAt (fun q : ℝ×ℝ => bot s a b q.1) (u,0) := by
    unfold bot rel;fun_prop (disch:=positivity)
  have hd : ContinuousAt (fun q : ℝ×ℝ => top s a b q.1) (u,0) := by
    unfold top rel;exact ContinuousAt.sub (by fun_prop) (continuousAt_fst.mul hb)
  have hp : ContinuousAt (fun q : ℝ×ℝ => price s q.1 a (bot s a b q.1) (top s a b q.1))
      (u,0) := by
    letI := ν_prob hs
    simp_rw [price_affine hs]
    have hc := affine_cont (T_int hs)
    exact (continuousAt_fst.mul (hc.continuousAt.comp
      (continuousAt_const.prodMk_nhds hb))).add
      (hc.continuousAt.comp (continuousAt_const.prodMk_nhds hd.neg))
  have hm : ContinuousAt (fun q : ℝ×ℝ => (1:ℝ)/LB.mass s q.1 q.2) (u,0) :=
    continuousAt_const.div (by unfold LB.mass V₀;fun_prop)
      (mass_pos hs hu le_rfl).ne'
  unfold factor allowance V₀ lin rem C₀ κ
  fun_prop (disch:=positivity)

theorem local_cont₂ (hs : 0<1+2*s) (hu : 0<u) (b d : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => factor₂ s q.1 b (out s b d q.1) (lean s b d q.1) q.2) (u,0) := by
  have hd : ContinuousAt (fun q : ℝ×ℝ => out s b d q.1) (u,0) := by
    unfold out rel;fun_prop
  have he : ContinuousAt (fun q : ℝ×ℝ => lean s b d q.1) (u,0) := by
    unfold lean out rel;fun_prop
  have hp : ContinuousAt (fun q : ℝ×ℝ => price₂ s q.1 b (out s b d q.1) (lean s b d q.1))
      (u,0) := by
    letI := ν_prob hs
    simp_rw [price₂_affine hs]
    exact ((affine_cont (T_int hs)).continuousAt.comp
      ((continuousAt_const.sub (continuousAt_fst.mul continuousAt_const)).prodMk_nhds hd.neg)).add
      ((affine_cont (joint_int hs)).continuousAt.comp (continuousAt_const.prodMk_nhds he))
  have hm : ContinuousAt (fun q : ℝ×ℝ => (1:ℝ)/LB.mass s q.1 q.2) (u,0) :=
    continuousAt_const.div (by unfold LB.mass V₀;fun_prop)
      (mass_pos hs hu le_rfl).ne'
  unfold factor₂ allowance₂ V₀ C₂ rem₂ tail span
  fun_prop (disch:=positivity)

end Planar.OK
