import LBHelpers

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {p : ℝ} {x : E}

def height (u c : ℝ) (q : E) := max 0 (max (q 0) (q 1-(u-1)*q 0-c))

theorem height_nn (u c : ℝ) (q : E) : 0 ≤ height u c q := le_max_left _ _

theorem height_iff {q : E} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ q i) ∧ height u c q ≤ t ↔ q ∈ slice u c t := by
  simp only [height,slice,mem_setOf_eq,mem_Icc,max_le_iff,ht,true_and]
  constructor
  · rintro ⟨h,hz,hy⟩
    exact ⟨⟨h _,hz⟩,h _,by linarith⟩
  rintro ⟨⟨h0,hz⟩,h1,hy⟩
  refine ⟨?_,hz,by linarith⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem zero_mem (u : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) : (0 : E) ∈ slice u c t := by
  simp [slice,ht,add_nonneg ht hc]

theorem mix {α β : ℝ} {q r : E} (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1)
    (hq : q ∈ slice u c w) (hr : r ∈ slice u c v) :
    α • q + β • r ∈ slice u c (α*w+β*v) := by
  rcases hq with ⟨⟨h0,hz⟩,h1,hy⟩
  rcases hr with ⟨⟨g0,gz⟩,g1,gy⟩
  change (α*q 0+β*r 0) ∈ Icc 0 (α*w+β*v) ∧
      (α*q 1+β*r 1) ∈ Icc 0 (α*w+β*v+c+(u-1)*(α*q 0+β*r 0))
  refine ⟨⟨add_nonneg (mul_nonneg ha h0) (mul_nonneg hb g0),
    add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left gz hb)⟩,
    add_nonneg (mul_nonneg ha h1) (mul_nonneg hb g1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left gy hb,
    congrArg (fun x => x*c) he]

def density (s u c p : ℝ) (x : E) :=
  if (∀ i, 0 ≤ x i) ∧ s * height u c x < 1 then p * BP.psi s (height u c x) else 0

theorem bounds (hp : 0 < p) (s u c : ℝ) (x : E) :
    0 ≤ density s u c p x ∧ density s u c p x ≤ p := by
  unfold density
  split
  next h =>
    exact ⟨(mul_pos hp (Real.exp_pos _)).le,mul_le_of_le_one_right hp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TD.time_nonneg (height_nn _ _ _) h.2)))⟩
  exact ⟨le_rfl,hp.le⟩

theorem lev (hp : 0 < p) (ht : 0 ≤ t) :
    p * Real.exp (-t) ≤ density s u c p x ↔ x ∈ slice u c (T s t) := by
  have he := (T_strict s).monotone ht
  rw [T_zero] at he
  rw [← height_iff he]
  constructor
  · intro h
    unfold density at h
    split at h
    next hn =>
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)))
      rw [TD.transform_time (height_nn _ _ _) hn.2] at hh
      exact ⟨hn.1,hh⟩
    exact (not_le.mpr (mul_pos hp (Real.exp_pos _)) h).elim
  rintro ⟨hx,hu⟩
  have hc' : s * height u c x < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs (height_nn _ _ _)).trans_lt zero_lt_one
  rw [density,if_pos ⟨hx,hc'⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hp.le
  exact (T_strict s).le_iff_le.mp (by rw [TD.transform_time (height_nn _ _ _) hc']; exact hu)



theorem usc (hp : 0 < p) (s u c : ℝ) :
    UpperSemicontinuous (density s u c p : E → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro C
  by_cases hc : C ≤ 0
  · have he : (density s u c p : E → ℝ) ⁻¹' Ici C = univ :=
      eq_univ_of_forall fun x => hc.trans (bounds hp s u c x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : C ≤ p
  · let y := Real.log (p/C)
    have hc' : 0 < C := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : p * Real.exp (-y) = C := by
      rw [Real.exp_neg,Real.exp_log (div_pos hp hc'),inv_div,mul_div_cancel₀ _ hp.ne']
    have e : (density s u c p : E → ℝ) ⁻¹' Ici C = slice u c (T s y) := by
      ext x
      rw [mem_preimage,mem_Ici,← he,lev hp hy]
    rw [e]
    exact (show IsClosed (slice u c (T s y)) from by
      exact ((isClosed_le continuous_const (proj 0)).inter (isClosed_le (proj 0) continuous_const)).inter
        ((isClosed_le continuous_const (proj 1)).inter (isClosed_le (proj 1)
          (continuous_const.add (continuous_const.mul (proj 0))))))
  · have he : (density s u c p : E → ℝ) ⁻¹' Ici C = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (bounds hp s u c x).2)
    rw [he]
    exact isClosed_empty

theorem peak (hp : 0 < p) (s : ℝ) (hc : 0 ≤ c) :
    M (density s u c p : E → ℝ) = p := by
  have h₀ : density s u c p (0 : E) = p := by
    refine le_antisymm (bounds hp s u c _).2 ?_
    simpa using (lev (s:=s) hp (le_refl (0:ℝ))).mpr
      (show (0 : E) ∈ slice u c (T s 0) by rw [T_zero];exact zero_mem u hc le_rfl)
  refine IsGreatest.csSup_eq ⟨⟨0,h₀⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (bounds hp s u c x).2

theorem pos_height (hp : 0 < p) (hx : 0 < density s u c p x) :
    (∀ i, 0 ≤ x i) ∧ s * height u c x < 1 ∧
    T s (Real.log (p/density s u c p x)) = height u c x := by
  unfold density at *
  split at hx
  next h =>
    refine ⟨h.1,h.2,?_⟩
    rw [if_pos h,BP.psi,Real.exp_neg,← div_eq_mul_inv,div_div_cancel₀ hp.ne',Real.log_exp,
      TD.transform_time (height_nn _ _ _) h.2]
  exact (lt_irrefl _ hx).elim

theorem join {a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hx : 0 < density s u c p x) (hz : 0 < density s u c p z) :
    0 < density s u c p (a • x + b • z) ∧
    T s (Real.log (p / density s u c p (a • x + b • z))) ≤
      a*T s (Real.log (p / density s u c p x)) + b*T s (Real.log (p / density s u c p z)) := by
  obtain ⟨hx₀,hxs,hx'⟩ := pos_height hp hx
  obtain ⟨hz₀,hzs,hz'⟩ := pos_height hp hz
  have hn := add_nonneg (mul_nonneg ha (height_nn u c x)) (mul_nonneg hb (height_nn u c z))
  obtain ⟨hw,hj⟩ := (height_iff (c:=c) (u:=u) hn).mpr (mix ha hb he
    ((height_iff (height_nn u c x)).mp ⟨hx₀,le_rfl⟩) ((height_iff (height_nn u c z)).mp ⟨hz₀,le_rfl⟩))
  have hb' : s * (a*height u c x+b*height u c z) < 1 := by
    have h₁ := mul_nonneg hb (sub_pos.mpr hzs).le
    rcases ha.eq_or_lt with h|h
    · rw [← h] at he
      rw [← h,zero_mul,zero_add,show b = 1 by linarith only [he],one_mul]
      exact hzs
    linarith only [he,h₁,mul_pos h (sub_pos.mpr hxs)]
  have hu : s * height u c (a • x + b • z) < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj hs) hb'
    exact (mul_nonpos_of_nonpos_of_nonneg hs (height_nn _ _ _)).trans_lt zero_lt_one
  have hm : 0 < density s u c p (a • x + b • z) := by
    rw [density,if_pos ⟨hw,hu⟩]
    exact mul_pos hp (Real.exp_pos _)
  exact ⟨hm,by rw [(pos_height hp hm).2.2,hx',hz'];exact hj⟩

theorem cost (hp : 0 < p) (s u c : ℝ) :
    ConvexOn ℝ (positive (density s u c p : E → ℝ))
      (fun x => T s (-Real.log (density s u c p x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (join hp ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : E) (hw : 0 < density s u c p w) :
      T s (Real.log (p/density s u c p w)) =
      T s (Real.log p)+Real.exp (-s*Real.log p)*T s (-Real.log (density s u c p w)) := by
    rw [Real.log_div hp.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨h,hg⟩ := join hp ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ h] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log p))
  linarith only [hg,congrArg (fun r => r*T s (Real.log p)) he]


end Planar.LB
