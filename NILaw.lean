import NIShape

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BP BL Ref

namespace Motion
variable (D : Motion n ι) {c r : ℝ}

def mass (s c : ℝ) := ∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (D.body c (T s y))

def lawFn (s c : ℝ) := D.density s c (1/D.mass s c)

theorem law (hn : 0<n) (hc : 0<c) (hm : 0<D.mass s c) :
    Law s (D.lawFn s c) ∧ M (D.lawFn s c)=1/D.mass s c ∧
    ∀ t≥0, level (D.lawFn s c) t=D.body c (T s t) := by
  let p := 1/D.mass s c
  let F := fun y => (p*volume.real (D.body c (T s y)))^((n:ℝ)⁻¹)
  have hp : 0<p := one_div_pos.mpr hm
  have hu := D.usc hp s c
  have hlev (t : ℝ) (ht : 0≤t) :
      {x : Space n | p*Real.exp (-t) ≤ D.density s c p x} = D.body c (T s t) :=
    Set.ext (fun _ => D.lev hp ht)
  have hK (t : ℝ) (ht : 0<t) : IsCompact {x : Space n | p*Real.exp (-t) ≤ D.density s c p x} := by
    rw [hlev t ht.le,body,D.hf.minkowski (T_pos s ht) hc]
    exact (D.hk.compact.smul _).add (D.hp.smul _)
  have hpow (t : ℝ) : (F t)^n = p*volume.real (D.body c (T s t)) :=
    Real.rpow_inv_natCast_pow (mul_nonneg hp.le measureReal_nonneg) hn.ne'
  have hV (t : ℝ) (ht : 0<t) :
      p*volume.real {x : Space n | p*Real.exp (-t) ≤ D.density s c p x}=(F t)^n := by
    rw [hlev t ht.le,hpow t]
  have h₀ : BP.moment n F 0 = 1 := by
    have hw : p*D.mass s c=1 := by unfold p;rw [one_div,inv_mul_cancel₀ hm.ne']
    rw [← hw,mass,← integral_const_mul,BP.moment]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [hpow t]
    ring
  obtain ⟨hi,hj⟩ := PR.layer_mass hp hu.measurable
    (fun x => (D.bounds hp s c x).1) (fun x => (D.bounds hp s c x).2) hK hV h₀
  refine ⟨⟨fun x => (D.bounds hp s c x).1,hi,hj,hu,PR.shape_of_cost (D.cost hp s c)⟩,
    D.peak hp s hc.le,?_⟩
  intro t ht
  rw [level,lawFn,D.peak hp s hc.le]
  exact hlev _ ht

end Motion

end Planar.NI
