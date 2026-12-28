import BAPChart
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

theorem anchors (hn : 0<n) (h : Roots n s u v) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (e : Space n ≃L[ℝ] Space n) (o w z : Space n) :
    slice s u v f e o w z v = move (normalized f v e o) (-w) z ∧
    slice s u v f e o w z u = move (normalized f u e o) w z := by
  obtain ⟨hu,hv⟩ := H_unit hf hn h.lo h.hi hk 0
  have hd := sub_pos.mpr (T_strict s h.hi)
  have hm := add_pos_of_pos_of_nonneg (T_pos s h.lo) hc
  constructor
  · rw [slice,alpha,bracket,sub_self,zero_div,zero_mul,zero_div,mul_zero,zero_sub,
      neg_one_smul,body_eq hn hf (h.lo.trans h.hi) hk hc hv,move,center_twice]
    rfl
  rw [slice,alpha,bracket,div_self hd.ne',one_mul,div_self hm.ne',mul_one,
    show (2:ℝ)-1=1 by norm_num,one_smul,body_eq hn hf h.lo hk hc hu,move,center_twice]
  rfl

set_option maxHeartbeats 900000 in
theorem slice_mix (hf : Law s f) (hc : 0≤offsetF s u v f)
    (e : Space n ≃L[ℝ] Space n) (o w z : Space n)
    (hy : 0<y) (hp : 0<p) (hq : 0<q) (ht : t∈Icc (0:ℝ) 1)
    (hm : t*T s y+(1-t)*T s p=T s q) :
    ON.segment (slice s u v f e o w z p) (slice s u v f e o w z y)
      (OW.coeff s y q t (offsetF s u v f)) ⊆ slice s u v f e o w z q := by
  let c := offsetF s u v f
  let a := OW.coeff s y q t c
  let X := fun b => aff e o '' H s u v f 0 b
  let Z := fun b => z+(2*alpha s u v c b-1) • w
  have hd : 0<T s q+c := add_pos_of_pos_of_nonneg (T_pos s hq) hc
  have hd' : 0<T s y+c := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have hd'' : 0<T s p+c := add_pos_of_pos_of_nonneg (T_pos s hp) hc
  have h₁ : 1-a=(1-t)*(T s p+c)/(T s q+c) := by
    unfold a OW.coeff
    field_simp
    linarith only [hm]
  have h₂ : a*alpha s u v c y+(1-a)*alpha s u v c p=alpha s u v c q := by
    rw [h₁]
    have he : t*bracket s u v y+(1-t)*bracket s u v p=bracket s u v q := by
      unfold bracket
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      congr 1
      linarith only [hm]
    unfold alpha
    rw [←he]
    unfold a OW.coeff
    field_simp
    ring
  have h₃ : a • Z y+(1-a) • Z p=Z q := by
    unfold Z
    rw [←h₂]
    module
  have h₄ : mix (X y) (X p) a ⊆ X q := by
    unfold X
    rw [mix_aff]
    apply Set.image_mono
    have hh := HG.body_mix hf hc (JGTV.scale s u v f) (0:Space n)
      (MT.T_mem s hy) (MT.T_mem s hp) (MT.T_mem s hq) ht.1 ht.2 hm
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact hh x hx b hb
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change Z q+((1-a) • x+a • b) ∈ X q
  rw [←h₃,add_comm ((1-a) • x),add_add_add_comm,←smul_add,←smul_add]
  exact h₄ (Set.add_mem_add (Set.smul_mem_smul_set hb) (Set.smul_mem_smul_set hx))
end Planar.BAP
