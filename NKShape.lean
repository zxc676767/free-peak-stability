import NKBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {p : ℝ} {z : E}

def shiftFn (s u c a p : ℝ) (x : E) :=
  if 0 ≤ x 1 ∧ s * htFn u c a x < 1 then p * BP.psi s (htFn u c a x) else 0

theorem boundsA (hp : 0 < p) (s u c a : ℝ) (x : E) :
    0 ≤ shiftFn s u c a p x ∧ shiftFn s u c a p x ≤ p := by
  unfold shiftFn
  split
  next h =>
    exact ⟨(mul_pos hp (Real.exp_pos _)).le,mul_le_of_le_one_right hp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TD.time_nonneg (htFn_nn _ _ _ _) h.2)))⟩
  exact ⟨le_rfl,hp.le⟩

theorem levA (ang : Angle u a) (hp : 0 < p) (ht : 0 ≤ t) :
    p * Real.exp (-t) ≤ shiftFn s u c a p x ↔ x ∈ box u c (T s t) (a*T s t) := by
  have he := (T_strict s).monotone ht
  rw [T_zero] at he
  rw [← htFn_iff ang he]
  constructor
  · intro h
    unfold shiftFn at h
    split at h
    next hn =>
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)))
      rw [TD.transform_time (htFn_nn _ _ _ _) hn.2] at hh
      exact ⟨hn.1,hh⟩
    exact (not_le.mpr (mul_pos hp (Real.exp_pos _)) h).elim
  rintro ⟨hx,hu⟩
  have hc' : s * htFn u c a x < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs (htFn_nn _ _ _ _)).trans_lt zero_lt_one
  rw [shiftFn,if_pos ⟨hx,hc'⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hp.le
  exact (T_strict s).le_iff_le.mp (by rw [TD.transform_time (htFn_nn _ _ _ _) hc']; exact hu)



theorem uscA (ang : Angle u a) (hp : 0 < p) (s c : ℝ) :
    UpperSemicontinuous (shiftFn s u c a p : E → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro C
  by_cases hc : C ≤ 0
  · have he : (shiftFn s u c a p : E → ℝ) ⁻¹' Ici C = univ :=
      eq_univ_of_forall fun x => hc.trans (boundsA hp s u c a x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : C ≤ p
  · let y := Real.log (p/C)
    have hc' : 0 < C := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : p * Real.exp (-y) = C := by
      rw [Real.exp_neg,Real.exp_log (div_pos hp hc'),inv_div,mul_div_cancel₀ _ hp.ne']
    have e : (shiftFn s u c a p : E → ℝ) ⁻¹' Ici C = box u c (T s y) (a*T s y) := by
      ext x
      rw [mem_preimage,mem_Ici,← he,levA ang hp hy]
    rw [e]
    exact (compactBox ..).isClosed
  · have he : (shiftFn s u c a p : E → ℝ) ⁻¹' Ici C = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (boundsA hp s u c a x).2)
    rw [he]
    exact isClosed_empty

theorem peakA (ang : Angle u a) (hp : 0 < p) (s : ℝ) (hc : 0 ≤ c) :
    M (shiftFn s u c a p : E → ℝ) = p := by
  have h₀ : shiftFn s u c a p (0 : E) = p := by
    refine le_antisymm (boundsA hp s u c a _).2 ?_
    simpa using (levA (s:=s) ang hp (le_refl (0:ℝ))).mpr
      (show (0 : E) ∈ box u c (T s 0) (a*T s 0) by simp [mem_box,hc,T_zero])
  refine IsGreatest.csSup_eq ⟨⟨0,h₀⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (boundsA hp s u c a x).2

theorem pos_htFn (hp : 0 < p) (hx : 0 < shiftFn s u c a p x) :
    0 ≤ x 1 ∧ s * htFn u c a x < 1 ∧
    T s (Real.log (p/shiftFn s u c a p x)) = htFn u c a x := by
  unfold shiftFn at *
  split at hx
  next h =>
    refine ⟨h.1,h.2,?_⟩
    rw [if_pos h,BP.psi,Real.exp_neg,← div_eq_mul_inv,div_div_cancel₀ hp.ne',Real.log_exp,
      TD.transform_time (htFn_nn _ _ _ _) h.2]
  exact (lt_irrefl _ hx).elim

theorem joinA (ang : Angle u a) {α β₀ : ℝ} (hp : 0 < p) (ha : 0 ≤ α) (hb : 0 ≤ β₀) (he : α+β₀ = 1)
    (hx : 0 < shiftFn s u c a p x) (hz : 0 < shiftFn s u c a p z) :
    0 < shiftFn s u c a p (α • x + β₀ • z) ∧
    T s (Real.log (p / shiftFn s u c a p (α • x + β₀ • z))) ≤
      α*T s (Real.log (p / shiftFn s u c a p x)) + β₀*T s (Real.log (p / shiftFn s u c a p z)) := by
  obtain ⟨hx₀,hxs,hx'⟩ := pos_htFn hp hx
  obtain ⟨hz₀,hzs,hz'⟩ := pos_htFn hp hz
  have hn := add_nonneg (mul_nonneg ha (htFn_nn u c a x)) (mul_nonneg hb (htFn_nn u c a z))
  obtain ⟨hw,hj⟩ := (htFn_iff (c:=c) ang hn).mpr (mixBox ha hb he
    ((htFn_iff ang (htFn_nn u c a x)).mp ⟨hx₀,le_rfl⟩) ((htFn_iff ang (htFn_nn u c a z)).mp ⟨hz₀,le_rfl⟩))
  have hb' : s * (α*htFn u c a x+β₀*htFn u c a z) < 1 := by
    have h₁ := mul_nonneg hb (sub_pos.mpr hzs).le
    rcases ha.eq_or_lt with h|h
    · rw [← h] at he
      rw [← h,zero_mul,zero_add,show β₀ = 1 by linarith only [he],one_mul]
      exact hzs
    linarith only [he,h₁,mul_pos h (sub_pos.mpr hxs)]
  have hu : s * htFn u c a (α • x + β₀ • z) < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj hs) hb'
    exact (mul_nonpos_of_nonpos_of_nonneg hs (htFn_nn _ _ _ _)).trans_lt zero_lt_one
  have hm : 0 < shiftFn s u c a p (α • x + β₀ • z) := by
    rw [shiftFn,if_pos ⟨hw,hu⟩]
    exact mul_pos hp (Real.exp_pos _)
  exact ⟨hm,by rw [(pos_htFn hp hm).2.2,hx',hz'];exact hj⟩

theorem costA (ang : Angle u a) (hp : 0 < p) (s c : ℝ) :
    ConvexOn ℝ (positive (shiftFn s u c a p : E → ℝ))
      (fun x => T s (-Real.log (shiftFn s u c a p x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (joinA ang hp ha hb he hx hy).1,?_⟩
  intro x hx y hy α β₀ ha hb he
  have ht (w : E) (hw : 0 < shiftFn s u c a p w) :
      T s (Real.log (p/shiftFn s u c a p w)) =
      T s (Real.log p)+Real.exp (-s*Real.log p)*T s (-Real.log (shiftFn s u c a p w)) := by
    rw [Real.log_div hp.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨h,hg⟩ := joinA ang hp ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ h] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log p))
  linarith only [hg,congrArg (fun r => r*T s (Real.log p)) he]



end Planar.NK
