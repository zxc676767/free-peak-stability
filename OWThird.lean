import OWTranslate
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

def coeff (s y q t c : ℝ) := t*(T s y+c)/(T s q+c)

theorem coeff_in (hy : 0<y) (hp : 0<p) (hq : 0<q)
    (ht : t∈Ioo (0:ℝ) 1) (he : t*T s y+(1-t)*T s p=T s q) {c : ℝ} (hc : 0≤c) :
    coeff s y q t c ∈ Ioo (0:ℝ) 1 := by
  unfold coeff
  have hq' := add_pos_of_pos_of_nonneg (T_pos s hq) hc
  have hy' := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  refine ⟨div_pos (mul_pos ht.1 hy') hq', (div_lt_one hq').mpr ?_⟩
  linarith only [he,mul_pos (sub_pos.mpr ht.2) (add_pos_of_pos_of_nonneg (T_pos s hp) hc)]

theorem third (hn : 0<n) (h : Roots n s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (hy : 0<y) (hp : 0<p) (hq : 0<q)
    (ht : t∈Ioo (0:ℝ) 1) (he : t*T s y+(1-t)*T s p=T s q)
    (hp' : p=u ∨ p=v) (hq' : q=u ∨ q=v)
    (hmap : MeasurePreserving e volume volume) (o w w' z : Space n) :
    ∃ Y, PR.Solid Y ∧ volume.real Y=1 ∧
    ON.segment (move (normalized f p e o) w z) (OT.beta s u v y f • Y)
      (coeff s y q t (offsetF s u v f)) ⊆ move (normalized f q e o) w' z := by
  have hx := secant_cross (profile_arc hf hn) h.lo h.hi hk
  have hv : 0<secant s u v f y := hx.second.pos _ hy
  have hb : 0<OT.beta s u v y f := div_pos (hx.first.pos _ hy) hv
  have hu := H_unit hf hn h.lo h.hi hk 0
  have anchor {b : ℝ} (hm : 0<b) (ha : b=u ∨ b=v) :
      unitLevel f b=H s u v f 0 b :=
    (body_eq hn hf hm hk hc (by rcases ha with rfl|rfl;exact hu.1;exact hu.2)).symm
  rw [normalized,normalized,anchor hp hp',anchor hq hq']
  have ht' := HG.body_solid hf (scale_pos hf hk) hc (0:Space n) (MT.T_mem s hy)
  refine translate (coeff_in hy hp hq ht he hc).1 hb
    (C:=aff e o '' H s u v f 0 y) (solid_aff hmap o ht') ?_ ?_ w w' z
  · rw [volume_aff hmap,OT.beta,div_pow,eq_div_iff (pow_pos hv n).ne',mul_comm]
    exact H_volume hf hn hk hc 0 hy
  rw [mix_aff]
  apply Set.image_mono
  have hh := HG.body_mix hf hc (JGTV.scale s u v f) (0:Space n)
    (MT.T_mem s hy) (MT.T_mem s hp) (MT.T_mem s hq) ht.1.le ht.2.le he
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb',rfl⟩,rfl⟩
  exact hh a ha b hb'
end Planar.OW
