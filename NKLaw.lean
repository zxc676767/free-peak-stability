import NKShape

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def tilted (s u c a : ℝ) : E → ℝ := shiftFn s u c a (1/mass s u c)

theorem normalizedA (hs : 0 < 1+2*s) (ang : Angle u a) (hc : 0 ≤ c) :
    Law s (tilted s u c a) ∧ M (tilted s u c a) = 1/mass s u c ∧
    ∀ y > 0, level (tilted s u c a) y = box u c (T s y) (a*T s y) := by
  let p := 1/mass s u c
  let F := fun y => (p * volume.real (box u c (T s y) (a*T s y)))^((2:ℝ)⁻¹)
  have hp : 0 < p := one_div_pos.mpr (LB.mass_pos hs ang.hu hc)
  have huc := uscA ang hp s c
  have hlev (t : ℝ) (ht : 0 < t) :
      {x : E | p * Real.exp (-t) ≤ shiftFn s u c a p x} = box u c (T s t) (a*T s t) :=
    Set.ext (fun _ => levA ang hp ht.le)
  have hK (t : ℝ) (ht : 0 < t) :
      IsCompact {x : E | p*Real.exp (-t) ≤ shiftFn s u c a p x} := by
    rw [hlev t ht];exact compactBox ..
  have hpow (t : ℝ) : (F t)^2 = p * volume.real (box u c (T s t) (a*T s t)) := by
    have hv := measureReal_nonneg (μ:=volume) (s:=box u c (T s t) (a*T s t))
    simpa [F] using Real.rpow_inv_natCast_pow
      (mul_nonneg hp.le hv) (by decide : (2:ℕ) ≠ 0)
  have hV (t : ℝ) (ht : 0 < t) :
      p * volume.real {x : E | p*Real.exp (-t) ≤ shiftFn s u c a p x} = (F t)^2 := by
    rw [hlev t ht,hpow t]
  have h₀ : BP.moment 2 F 0 = 1 := by
    have hw : p*mass s u c = 1 := by unfold p;rw [one_div,inv_mul_cancel₀ (LB.mass_pos hs ang.hu hc).ne']
    rw [← hw,← area_moment hs ang.hu hc,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [hpow t,box,LP.move_vol]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp huc.measurable
    (fun x => (boundsA hp s u c a x).1) (fun x => (boundsA hp s u c a x).2) hK hV h₀
  refine ⟨⟨fun x => (boundsA hp s u c a x).1,hi,hj,huc,PR.shape_of_cost (costA ang hp s c)⟩,
    peakA ang hp s hc,?_⟩
  intro t ht
  rw [level,tilted,peakA ang hp s hc]
  exact hlev _ ht

theorem exact_gapA (hs : 0<1+2*s) (ang : Angle u a) (hc : 0≤c) :
    V.errorV s (tilted s u c a) = ((c/V₀ u)/(2+(1+2*s)*(c/V₀ u)))^2 := by
  have hp := vol_pos ang.hu
  have hw := div_nonneg hc hp.le
  have ha := adm hs
  obtain ⟨hf,_,hl⟩ := normalizedA hs ang hc
  have hv (y : ℝ) (hy : 0 < y) :
      volume.real (level (tilted s u c a) y) = V₀ u*((T s y+c/V₀ u)*(T s y)^1) := by
    rw [hl _ hy,areaBox ang.hu hc (T_pos s hy).le]
    field_simp
    ring
  rw [(FG.volume_rules (P:=fun y => (T s y+c/V₀ u)*(T s y)^1) (by decide) ha hf hv).2]
  have he := (HB.vgap_eq (m:=1) ha hw).symm.trans (HB.exact_gap (m:=1) ha hw)
  norm_num at he
  rw [← he]
  simp only [FG.vgap,HB.count ha _ (le_refl 2),HB.count ha _ (Nat.zero_le 2),
    HB.count ha _ (by decide : 1 ≤ 2)]


end Planar.NK
