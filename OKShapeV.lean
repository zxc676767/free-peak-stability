import OKTile


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {p : ℝ} {z : E}

def rawV (s u c : ℝ) (v : E) (p : ℝ) (x : E) :=
  if (times u c v x).Nonempty ∧ s * htV u c v x < 1 then p * BP.psi s (htV u c v x) else 0

theorem boundsV (hp : 0 < p) (s u c : ℝ) (v : E) (x : E) :
    0 ≤ rawV s u c v p x ∧ rawV s u c v p x ≤ p := by
  unfold rawV
  split
  next h =>
    exact ⟨(mul_pos hp (Real.exp_pos _)).le,mul_le_of_le_one_right hp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TD.time_nonneg (htV_nn _ _ _ _) h.2)))⟩
  exact ⟨le_rfl,hp.le⟩

theorem levV (ang : v∈LB.slice u 0 1) (hp : 0 < p) (ht : 0 ≤ t) :
    p * Real.exp (-t) ≤ rawV s u c v p x ↔ x ∈ tile u c v (T s t) := by
  have he := (T_strict s).monotone ht
  rw [T_zero] at he
  rw [← htV_iff ang he]
  constructor
  · intro h
    unfold rawV at h
    split at h
    next hn =>
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)))
      rw [TD.transform_time (htV_nn _ _ _ _) hn.2] at hh
      exact ⟨hn.1,hh⟩
    exact (not_le.mpr (mul_pos hp (Real.exp_pos _)) h).elim
  rintro ⟨hx,hu⟩
  have hc' : s * htV u c v x < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs (htV_nn _ _ _ _)).trans_lt zero_lt_one
  rw [rawV,if_pos ⟨hx,hc'⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hp.le
  exact (T_strict s).le_iff_le.mp (by rw [TD.transform_time (htV_nn _ _ _ _) hc']; exact hu)



theorem uscV (ang : v∈LB.slice u 0 1) (hp : 0 < p) (s c : ℝ) :
    UpperSemicontinuous (rawV s u c v p : E → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro C
  by_cases hc : C ≤ 0
  · have he : (rawV s u c v p : E → ℝ) ⁻¹' Ici C = univ :=
      eq_univ_of_forall fun x => hc.trans (boundsV hp s u c v x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : C ≤ p
  · let y := Real.log (p/C)
    have hc' : 0 < C := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : p * Real.exp (-y) = C := by
      rw [Real.exp_neg,Real.exp_log (div_pos hp hc'),inv_div,mul_div_cancel₀ _ hp.ne']
    have e : (rawV s u c v p : E → ℝ) ⁻¹' Ici C = tile u c v (T s y) := by
      ext x
      rw [mem_preimage,mem_Ici,← he,levV ang hp hy]
    rw [e]
    exact (tile_compact ..).isClosed
  · have he : (rawV s u c v p : E → ℝ) ⁻¹' Ici C = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (boundsV hp s u c v x).2)
    rw [he]
    exact isClosed_empty

theorem peakV (ang : v∈LB.slice u 0 1) (hp : 0 < p) (s : ℝ) (hc : 0 ≤ c) :
    M (rawV s u c v p : E → ℝ) = p := by
  have h₀ : rawV s u c v p (0 : E) = p := by
    refine le_antisymm (boundsV hp s u c v _).2 ?_
    simpa using (levV (s:=s) ang hp (le_refl (0:ℝ))).mpr
      (show (0 : E) ∈ tile u c v (T s 0) by simp [mem_tile,hc,T_zero])
  refine IsGreatest.csSup_eq ⟨⟨0,h₀⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (boundsV hp s u c v x).2

theorem pos_htV (hp : 0 < p) (hx : 0 < rawV s u c v p x) :
    (times u c v x).Nonempty ∧ s * htV u c v x < 1 ∧
    T s (Real.log (p/rawV s u c v p x)) = htV u c v x := by
  unfold rawV at *
  split at hx
  next h =>
    refine ⟨h.1,h.2,?_⟩
    rw [if_pos h,BP.psi,Real.exp_neg,← div_eq_mul_inv,div_div_cancel₀ hp.ne',Real.log_exp,
      TD.transform_time (htV_nn _ _ _ _) h.2]
  exact (lt_irrefl _ hx).elim

theorem joinV (ang : v∈LB.slice u 0 1) {α β₀ : ℝ} (hp : 0 < p) (ha : 0 ≤ α) (hb : 0 ≤ β₀) (he : α+β₀ = 1)
    (hx : 0 < rawV s u c v p x) (hz : 0 < rawV s u c v p z) :
    0 < rawV s u c v p (α • x + β₀ • z) ∧
    T s (Real.log (p / rawV s u c v p (α • x + β₀ • z))) ≤
      α*T s (Real.log (p / rawV s u c v p x)) + β₀*T s (Real.log (p / rawV s u c v p z)) := by
  obtain ⟨hx₀,hxs,hx'⟩ := pos_htV hp hx
  obtain ⟨hz₀,hzs,hz'⟩ := pos_htV hp hz
  have hn := add_nonneg (mul_nonneg ha (htV_nn u c v x)) (mul_nonneg hb (htV_nn u c v z))
  obtain ⟨hw,hj⟩ := (htV_iff (γ:=c) ang hn).mpr (tile_mix ha hb he
    ((htV_iff ang (htV_nn u c v x)).mp ⟨hx₀,le_rfl⟩) ((htV_iff ang (htV_nn u c v z)).mp ⟨hz₀,le_rfl⟩))
  have hb' : s * (α*htV u c v x+β₀*htV u c v z) < 1 := by
    have h₁ := mul_nonneg hb (sub_pos.mpr hzs).le
    rcases ha.eq_or_lt with h|h
    · rw [← h] at he
      rw [← h,zero_mul,zero_add,show β₀ = 1 by linarith only [he],one_mul]
      exact hzs
    linarith only [he,h₁,mul_pos h (sub_pos.mpr hxs)]
  have hu : s * htV u c v (α • x + β₀ • z) < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj hs) hb'
    exact (mul_nonpos_of_nonpos_of_nonneg hs (htV_nn _ _ _ _)).trans_lt zero_lt_one
  have hm : 0 < rawV s u c v p (α • x + β₀ • z) := by
    rw [rawV,if_pos ⟨hw,hu⟩]
    exact mul_pos hp (Real.exp_pos _)
  exact ⟨hm,by rw [(pos_htV hp hm).2.2,hx',hz'];exact hj⟩

theorem costV (ang : v∈LB.slice u 0 1) (hp : 0 < p) (s c : ℝ) :
    ConvexOn ℝ (Dimension.positive (rawV s u c v p : E → ℝ))
      (fun x => T s (-Real.log (rawV s u c v p x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (joinV ang hp ha hb he hx hy).1,?_⟩
  intro x hx y hy α β₀ ha hb he
  have ht (w : E) (hw : 0 < rawV s u c v p w) :
      T s (Real.log (p/rawV s u c v p w)) =
      T s (Real.log p)+Real.exp (-s*Real.log p)*T s (-Real.log (rawV s u c v p w)) := by
    rw [Real.log_div hp.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨h,hg⟩ := joinV ang hp ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ h] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log p))
  linarith only [hg,congrArg (fun r => r*T s (Real.log p)) he]



def tileLaw (s u c : ℝ) (v : E) : E → ℝ := rawV s u c v (1/mass s u c)

theorem normalizedV (hs : 0 < 1+2*s) (hu : 0<u) (ang : v∈LB.slice u 0 1) (hc : 0 ≤ c) :
    Law s (tileLaw s u c v) ∧ M (tileLaw s u c v) = 1/mass s u c ∧
    ∀ y > 0, level (tileLaw s u c v) y = tile u c v (T s y) := by
  let p := 1/mass s u c
  let F := fun y => (p * volume.real (tile u c v (T s y)))^((2:ℝ)⁻¹)
  have hp : 0 < p := one_div_pos.mpr (LB.mass_pos hs hu hc)
  have huc := uscV ang hp s c
  have hlev (t : ℝ) (ht : 0 < t) :
      {x : E | p * Real.exp (-t) ≤ rawV s u c v p x} = tile u c v (T s t) :=
    Set.ext (fun _ => levV ang hp ht.le)
  have hK (t : ℝ) (ht : 0 < t) :
      IsCompact {x : E | p*Real.exp (-t) ≤ rawV s u c v p x} := by
    rw [hlev t ht];exact tile_compact ..
  have hpow (t : ℝ) : (F t)^2 = p * volume.real (tile u c v (T s t)) := by
    have hv := measureReal_nonneg (μ:=volume) (s:=tile u c v (T s t))
    simpa [F] using Real.rpow_inv_natCast_pow
      (mul_nonneg hp.le hv) (by decide : (2:ℕ) ≠ 0)
  have hV (t : ℝ) (ht : 0 < t) :
      p * volume.real {x : E | p*Real.exp (-t) ≤ rawV s u c v p x} = (F t)^2 := by
    rw [hlev t ht,hpow t]
  have h₀ : BP.moment 2 F 0 = 1 := by
    have hw : p*mass s u c = 1 := by unfold p;rw [one_div,inv_mul_cancel₀ (LB.mass_pos hs hu hc).ne']
    rw [← hw,← area_moment hs hu hc,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [hpow t,tile,LP.move_vol]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp huc.measurable
    (fun x => (boundsV hp s u c v x).1) (fun x => (boundsV hp s u c v x).2) hK hV h₀
  refine ⟨⟨fun x => (boundsV hp s u c v x).1,hi,hj,huc,PR.shape_of_cost (costV ang hp s c)⟩,
    peakV ang hp s hc,?_⟩
  intro t ht
  rw [level,tileLaw,peakV ang hp s hc]
  exact hlev _ ht


theorem tile_placed (hs : 0<1+2*s) (hu : 0<u) (ang : v∈LB.slice u 0 1) (hc : 0≤c) :
    Placed s u c v (tileLaw s u c v) := by
  obtain ⟨hf,_,hl⟩ := normalizedV hs hu ang hc
  exact ⟨hf,ang,hl⟩

end Planar.OK
