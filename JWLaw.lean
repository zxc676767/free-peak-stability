import JWCubic
import JWShape

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
variable {s : ℝ}

def mass (s c : ℝ) := Warp.V*FG.series 1 s lin quad (FG.rest 1 s (fun _ => endCoef)) c 0
def lawFn (s c : ℝ) : E → ℝ := density s c (1/mass s c)

theorem mass_pos (hs : 0 < 1+3*s) (hc : 0 ≤ c) : 0 < mass s c :=
  mul_pos constants.1 (series_pos (by norm_num;exact hs) hc)

theorem area_moment (hs : 0 < 1+3*s) (hc : 0 ≤ c) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y) * volume.real (slice c (T s y))) = mass s c := by
  have he := FG.poly_moment (m:=1) (s:=s) (by norm_num; exact hs)
    lin quad (fun _ => endCoef) c (Nat.zero_le 2)
  rw [mass,← he,BP.moment,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  dsimp only [Function.comp_apply,slice]
  rw [poly_volume hc (T_pos s hy).le]
  ring

theorem normalized (hs : 0 < 1+3*s) (hc : 0 ≤ c) :
    Law s (lawFn s c) ∧ M (lawFn s c) = 1/mass s c ∧
    ∀ y > 0, level (lawFn s c) y = slice c (T s y) := by
  let p := 1/mass s c
  let F := fun y => (p * volume.real (slice c (T s y)))^((3:ℝ)⁻¹)
  have hp : 0 < p := one_div_pos.mpr (mass_pos hs hc)
  have hu := usc hp s c
  have hlev (t : ℝ) (ht : 0 < t) :
      {x : E | p * Real.exp (-t) ≤ density s c p x} = slice c (T s t) :=
    Set.ext (fun _ => lev hp ht.le)
  have hK (t : ℝ) (ht : 0 < t) :
      IsCompact {x : E | p*Real.exp (-t) ≤ density s c p x} := by
    rw [hlev t ht];exact compact ..
  have hpow (t : ℝ) : (F t)^3 = p * volume.real (slice c (T s t)) := by
    have hv := measureReal_nonneg (μ:=volume) (s:=slice c (T s t))
    simpa [F] using Real.rpow_inv_natCast_pow
      (mul_nonneg hp.le hv) (by decide : (3:ℕ) ≠ 0)
  have hV (t : ℝ) (ht : 0 < t) :
      p * volume.real {x : E | p*Real.exp (-t) ≤ density s c p x} = (F t)^3 := by
    rw [hlev t ht,hpow t]
  have h₀ : BP.moment 3 F 0 = 1 := by
    have hw : p*mass s c = 1 := by unfold p;rw [one_div,inv_mul_cancel₀ (mass_pos hs hc).ne']
    rw [← hw,← area_moment hs hc,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [hpow t]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp hu.measurable
    (fun x => (bounds hp s c x).1) (fun x => (bounds hp s c x).2) hK hV h₀
  refine ⟨⟨fun x => (bounds hp s c x).1,hi,hj,hu,PR.shape_of_cost (cost hp s c)⟩,
    peak hp s hc,?_⟩
  intro t ht
  rw [level,lawFn,peak hp s hc]
  exact hlev _ ht
end Planar.JW
