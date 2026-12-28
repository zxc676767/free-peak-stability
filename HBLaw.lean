import HBShape

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

def mass (m : ℕ) (s c : ℝ) := FG.J (m+1) s 0 + c*FG.J m s 0
def lawFn (m : ℕ) (s c : ℝ) : Space (m+1) → ℝ := density s c (1/mass m s c)

theorem mass_pos (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (hc : 0 ≤ c) :
    0 < mass m s c :=
  add_pos_of_pos_of_nonneg (FG.J_pos hs)
    (mul_nonneg hc (FG.J_pos (smaller hs (Nat.le_succ m))).le)

theorem mass_eq (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (c : ℝ) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y) * ((T s y+c)*(T s y)^m)) = mass m s c := by
  have hi : IntegrableOn (fun y => Real.exp (-y)*(T s y)^(m+1)) (Ioi (0:ℝ)) := by
    simpa only [pow_zero,mul_one] using ref_int hs (Nat.zero_le 2)
  have hj : IntegrableOn (fun y => Real.exp (-y)*(T s y)^m) (Ioi (0:ℝ)) := by
    simpa only [pow_zero,mul_one] using ref_int (smaller hs (Nat.le_succ m)) (Nat.zero_le 2)
  have e (y : ℝ) : Real.exp (-y) * ((T s y+c)*(T s y)^m) =
      Real.exp (-y)*(T s y)^(m+1) + c*(Real.exp (-y)*(T s y)^m) := by
    rw [pow_succ];ring
  simp_rw [e]
  rw [integral_add hi (hj.const_mul c),integral_const_mul]
  simp only [mass,FG.J,BP.moment,pow_zero,mul_one]

theorem law (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (hc : 0 ≤ c) :
    Law s (lawFn m s c) ∧ M (lawFn m s c) = 1/mass m s c ∧
    ∀ t > 0, level (lawFn m s c) t = box m c (T s t) := by
  let p := 1/mass m s c
  let F := fun y => (p * ((T s y+c)*(T s y)^m))^(((m+1:ℕ):ℝ)⁻¹)
  have hp : 0 < p := one_div_pos.mpr (mass_pos hs hc)
  have hu := usc (m:=m) hp s c
  have hlev (t : ℝ) (ht : 0 < t) :
      {x : Space (m+1) | p * Real.exp (-t) ≤ density s c p x} = box m c (T s t) :=
    Set.ext (fun _ => lev hp ht.le)
  have hK (t : ℝ) (ht : 0 < t) : IsCompact {x : Space (m+1) | p*Real.exp (-t) ≤ density s c p x} := by
    rw [hlev t ht]
    exact box_compact ..
  have hpow (t : ℝ) (ht : 0 < t) : (F t)^(m+1) = p * ((T s t+c)*(T s t)^m) := by
    have ht' := T_pos s ht
    exact Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero m)
  have hV (t : ℝ) (ht : 0 < t) : p * volume.real {x : Space (m+1) | p*Real.exp (-t) ≤ density s c p x} =
      (F t)^(m+1) := by rw [hlev t ht,box_vol m hc (T_pos s ht).le,hpow t ht]
  have h₀ : BP.moment (m+1) F 0 = 1 := by
    have hw : p*mass m s c = 1 := by unfold p;rw [one_div,inv_mul_cancel₀ (mass_pos hs hc).ne']
    rw [← hw,← mass_eq hs,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    dsimp only
    rw [hpow t ht]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp hu.measurable
    (fun x => (bounds hp s c x).1) (fun x => (bounds hp s c x).2) hK hV h₀
  refine ⟨⟨fun x => (bounds hp s c x).1,hi,hj,hu,PR.shape_of_cost (cost m hp s c)⟩,
    peak m hp s hc,?_⟩
  intro t ht
  rw [level,lawFn,peak m hp s hc]
  exact hlev _ ht

end Planar.HB
