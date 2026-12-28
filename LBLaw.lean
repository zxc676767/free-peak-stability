import LBShape
import LBSlice

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def mass (s u c : ℝ) := V₀ u*FG.J 2 s 0+c*FG.J 1 s 0
def lawFn (s u c : ℝ) : E → ℝ := density s u c (1/mass s u c)

theorem adm (hs : 0<1+2*s) : 0<1+((2:ℕ):ℝ)*s := by norm_num;exact hs

theorem J1pos (hs : 0<1+2*s) : 0 < FG.J 1 s 0 :=
  FG.J_pos (smaller (adm hs) (by decide))

theorem mass_pos (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) : 0 < mass s u c :=
  add_pos_of_pos_of_nonneg (mul_pos (vol_pos hu) (FG.J_pos (adm hs)))
    (mul_nonneg hc (J1pos hs).le)

theorem area_moment (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y) * volume.real (slice u c (T s y))) = mass s u c := by
  have h := (vol_pos hu).ne'
  have he : mass s u c = V₀ u * HB.mass 1 s (c/V₀ u) := by
    unfold mass HB.mass
    field_simp
    exact mul_comm _ _
  rw [he,← HB.mass_eq (adm hs),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  dsimp only
  rw [slice_volume hu hc (T_pos s hy).le]
  field_simp
  ring

theorem normalized (hs : 0 < 1+2*s) (hu : 0<u) (hc : 0 ≤ c) :
    Law s (lawFn s u c) ∧ M (lawFn s u c) = 1/mass s u c ∧
    ∀ y > 0, level (lawFn s u c) y = slice u c (T s y) := by
  let p := 1/mass s u c
  let F := fun y => (p * volume.real (slice u c (T s y)))^((2:ℝ)⁻¹)
  have hp : 0 < p := one_div_pos.mpr (mass_pos hs hu hc)
  have huc := usc hp s u c
  have hlev (t : ℝ) (ht : 0 < t) :
      {x : E | p * Real.exp (-t) ≤ density s u c p x} = slice u c (T s t) :=
    Set.ext (fun _ => lev hp ht.le)
  have hK (t : ℝ) (ht : 0 < t) :
      IsCompact {x : E | p*Real.exp (-t) ≤ density s u c p x} := by
    rw [hlev t ht];exact compact ..
  have hpow (t : ℝ) : (F t)^2 = p * volume.real (slice u c (T s t)) := by
    have hv := measureReal_nonneg (μ:=volume) (s:=slice u c (T s t))
    simpa [F] using Real.rpow_inv_natCast_pow
      (mul_nonneg hp.le hv) (by decide : (2:ℕ) ≠ 0)
  have hV (t : ℝ) (ht : 0 < t) :
      p * volume.real {x : E | p*Real.exp (-t) ≤ density s u c p x} = (F t)^2 := by
    rw [hlev t ht,hpow t]
  have h₀ : BP.moment 2 F 0 = 1 := by
    have hw : p*mass s u c = 1 := by unfold p;rw [one_div,inv_mul_cancel₀ (mass_pos hs hu hc).ne']
    rw [← hw,← area_moment hs hu hc,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [hpow t]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp huc.measurable
    (fun x => (bounds hp s u c x).1) (fun x => (bounds hp s u c x).2) hK hV h₀
  refine ⟨⟨fun x => (bounds hp s u c x).1,hi,hj,huc,PR.shape_of_cost (cost hp s u c)⟩,
    peak hp s hc,?_⟩
  intro t ht
  rw [level,lawFn,peak hp s hc]
  exact hlev _ ht

theorem exact_gap (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) :
    V.errorV s (lawFn s u c) = ((c/V₀ u)/(2+(1+2*s)*(c/V₀ u)))^2 := by
  have hp := vol_pos hu
  have hw := div_nonneg hc hp.le
  have ha := adm hs
  obtain ⟨hf,_,hl⟩ := normalized hs hu hc
  have hv (y : ℝ) (hy : 0 < y) :
      volume.real (level (lawFn s u c) y) = V₀ u*((T s y+c/V₀ u)*(T s y)^1) := by
    rw [hl _ hy,slice_volume hu hc (T_pos s hy).le]
    field_simp
    ring
  rw [(FG.volume_rules (P:=fun y => (T s y+c/V₀ u)*(T s y)^1) (by decide) ha hf hv).2]
  have he := (HB.vgap_eq (m:=1) ha hw).symm.trans (HB.exact_gap (m:=1) ha hw)
  norm_num at he
  rw [← he]
  simp only [FG.vgap,HB.count ha _ (le_refl 2),HB.count ha _ (Nat.zero_le 2),
    HB.count ha _ (by decide : 1 ≤ 2)]

end Planar.LB
