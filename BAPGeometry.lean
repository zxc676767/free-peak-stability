import BAPMix
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

def Beyond (A B C : Set (Space n)) (a : ℝ) : Prop :=
  1<a ∧ ON.segment A C a⁻¹ ⊆ B

theorem Beyond.support (h : Beyond A B C α)
    (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (p : Dual n) :
    supVal C p ≤ (1-α)*supVal A p+α*supVal B p := by
  obtain ⟨h₁,h₂⟩ := h
  have hp : 0<α := zero_lt_one.trans h₁
  have ht : α⁻¹∈Icc (0:ℝ) 1 := ⟨(inv_pos.mpr hp).le,(inv_lt_one_of_one_lt₀ h₁).le⟩
  obtain ⟨x,hx,he,_⟩ := sup_bound (OQ.stable ha hc ht) p
  have hs := sup_mem hb (h₂ hx) p
  rw [←he,OQ.support ha hc ht,inv_mul_eq_div,sub_mul,inv_mul_eq_div] at hs
  field_simp at hs
  linarith only [(div_le_iff₀ hp).mp hs]

theorem inner (h : Roots n s u v) (hf : Law s f) (hc : 0≤offsetF s u v f)
    (e : Space n ≃L[ℝ] Space n) (o w z : Space n) (hy : y∈Icc u v) :
    alpha s u v (offsetF s u v f) y∈Icc (0:ℝ) 1 ∧
    ON.segment (slice s u v f e o w z v) (slice s u v f e o w z u)
      (alpha s u v (offsetF s u v f) y) ⊆ slice s u v f e o w z y := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  have ht : bracket s u v y ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ((T_strict s).monotone hy.2)) hd.le,
      (div_le_one hd).mpr (sub_le_sub_left ((T_strict s).monotone hy.1) _)⟩
  have hm : bracket s u v y*T s u+(1-bracket s u v y)*T s v=T s y := by
    unfold bracket;field_simp;ring
  have hv := h.lo.trans_le hy.1
  refine ⟨?_,slice_mix hf hc e o w z h.lo (h.lo.trans h.hi) hv ht hm⟩
  have hu := add_pos_of_pos_of_nonneg (T_pos s h.lo) hc
  refine ⟨div_nonneg (mul_nonneg ht.1 hu.le)
    (add_pos_of_pos_of_nonneg (T_pos s hv) hc).le,?_⟩
  exact (div_le_one (add_pos_of_pos_of_nonneg (T_pos s hv) hc)).mpr
    ((mul_le_of_le_one_left hu.le ht.2).trans (add_le_add ((T_strict s).monotone hy.1) le_rfl))

set_option linter.unusedVariables false in
theorem common (hn : 0<n) (h : Roots n s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (o w z : Space n) (hy : y∈Icc u v) :
    move (normalized f v e o) (-w) z ∩ move (normalized f u e o) w z ⊆
      slice s u v f e o w z y := by
  obtain ⟨hv,hu⟩ := anchors hn h hf hk hc e o w z
  rw [←hv,←hu]
  intro x hx
  apply (inner h hf hc e o w z hy).2
  let a := alpha s u v (offsetF s u v f) y
  exact ⟨_,⟨x,hx.1,rfl⟩,_,⟨x,hx.2,rfl⟩,by change (1-a) • x+a • x=x; rw [←add_smul,sub_add_cancel,one_smul]⟩

theorem exterior (h : Roots n s u v) (hf : Law s f) (hc : 0≤offsetF s u v f)
    (e : Space n ≃L[ℝ] Space n) (o w z : Space n) (hy : 0<y) :
    (y<u → Beyond (slice s u v f e o w z v) (slice s u v f e o w z u)
      (slice s u v f e o w z y) (alpha s u v (offsetF s u v f) y)) ∧
    (v<y → Beyond (slice s u v f e o w z u) (slice s u v f e o w z v)
      (slice s u v f e o w z y) (1-alpha s u v (offsetF s u v f) y)) := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  have hv := h.lo.trans h.hi
  have ha := add_pos_of_pos_of_nonneg (T_pos s h.lo) hc
  have hb := add_pos_of_pos_of_nonneg (T_pos s hv) hc
  have hh := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have aux {a b : ℝ} (h₁ : b∈Ioo (0:ℝ) 1) (h₂ : b*a=1) :
      1<a ∧ a⁻¹=b := by
    have hi : a=b⁻¹ := by rw [←one_div,eq_div_iff h₁.1.ne',mul_comm,h₂]
    rw [hi,inv_inv]
    exact ⟨(one_lt_inv₀ h₁.1).mpr h₁.2,rfl⟩
  constructor
  · intro hy'
    have he := sub_pos.mpr (T_strict s (hy'.trans h.hi))
    have ht : bracket s y v u∈Ioo (0:ℝ) 1 :=
      ⟨div_pos hd he,(div_lt_one he).mpr (sub_lt_sub_left (T_strict s hy') _)⟩
    have hm : bracket s y v u*T s y+(1-bracket s y v u)*T s v=T s u := by
      unfold bracket;field_simp;ring
    obtain ⟨h₁,h₂⟩ := aux (a:=alpha s u v (offsetF s u v f) y)
      (OW.coeff_in hy hv h.lo ht hm hc) (by unfold OW.coeff alpha bracket;field_simp)
    refine ⟨h₁,?_⟩
    rw [h₂]
    exact slice_mix hf hc e o w z hy hv h.lo (Ioo_subset_Icc_self ht) hm
  intro hy'
  have he := sub_pos.mpr (T_strict s (h.hi.trans hy'))
  let r := (T s v-T s u)/(T s y-T s u)
  have ht : r∈Ioo (0:ℝ) 1 :=
    ⟨div_pos hd he,(div_lt_one he).mpr (sub_lt_sub_right (T_strict s hy') _)⟩
  have hm : r*T s y+(1-r)*T s u=T s v := by unfold r;field_simp;ring
  obtain ⟨h₁,h₂⟩ := aux (a:=1-alpha s u v (offsetF s u v f) y)
    (OW.coeff_in hy h.lo hv ht hm hc) (by unfold OW.coeff alpha bracket r;field_simp;ring)
  refine ⟨h₁,?_⟩
  rw [h₂]
  exact slice_mix hf hc e o w z hy h.lo hv (Ioo_subset_Icc_self ht) hm

theorem exterior_support (hn : 0<n) (h : Roots n s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (o w z : Space n)
    (hy : 0<y) (hy' : y<u ∨ v<y) (p : Dual n) :
    let a := alpha s u v (offsetF s u v f) y
    supVal (slice s u v f e o w z y) p ≤
      (1-a)*supVal (move (normalized f v e o) (-w) z) p+
        a*supVal (move (normalized f u e o) w z) p := by
  obtain ⟨hv,hu⟩ := anchors hn h hf hk hc e o w z
  intro a
  rw [←hv,←hu]
  have hv' := slice_solid hf hk hc he o w z (h.lo.trans h.hi)
  have hu' := slice_solid hf hk hc he o w z h.lo
  have hy'' := slice_solid hf hk hc he o w z hy
  obtain ⟨h₁,h₂⟩ := exterior h hf hc e o w z hy
  rcases hy' with hy'|hy'
  · exact (h₁ hy').support hv' hu' hy'' p
  apply ((h₂ hy').support hu' hv' hy'' p).trans_eq
  unfold a
  ring

end Planar.BAP
