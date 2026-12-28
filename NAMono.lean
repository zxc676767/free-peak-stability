import NABridge
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem shorten {p q : Space n} (ha : Convex ℝ A) (hq : q∈A)
    (hx : x • p+(1-x) • q∈A) (hy : 0≤y) (hyx : y≤x) :
    y • p+(1-y) • q∈A := by
  rcases eq_or_lt_of_le (hy.trans hyx) with h|h
  · simp [show y=0 by linarith,hq]
  have hr := div_nonneg hy h.le
  have hs := sub_nonneg.mpr ((div_le_one h).mpr hyx)
  have hz := ha hx hq hr hs (by ring)
  rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul,div_mul_cancel₀ _ h.ne',
    show y/x*(1-x)+(1-y/x)=1-y by field_simp; ring] at hz
  exact hz

theorem left_mono (ha : Convex ℝ A) (hx : x<0) (hy : y<0) (hxy : x≤y) :
    A ∩ erosion A B (1-x)⁻¹ ⊆ A ∩ erosion A B (1-y)⁻¹ := by
  rintro p ⟨hp,hp'⟩
  refine ⟨hp,?_⟩
  intro q hq
  have hu : 0<1-y := by linarith
  have ht : 0<1-x := by linarith
  have hv := inv_anti₀ hu (sub_le_sub_left hxy 1)
  have hw : (1-y)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hm := hp' q hq
  rw [add_comm] at hm ⊢
  simpa only [sub_sub_cancel] using shorten (p:=q) (x:=1-(1-x)⁻¹)
    ha hp (by simpa only [sub_sub_cancel] using hm)
      (sub_nonneg.mpr hw) (sub_le_sub_left hv 1)

theorem right_mono (hb : Convex ℝ B) (hs : A ⊆ B) (hx : 1<x) (hxy : x≤y) :
    erosion B A x⁻¹ ⊆ erosion B A y⁻¹ := by
  have hu := zero_lt_one.trans hx
  intro p hp q hq
  exact shorten hb (hs hq) (hp q hq) (inv_nonneg.mpr (hu.le.trans hxy)) (inv_anti₀ hu hxy)

theorem mid_mono (hb : Convex ℝ B) (hs : A ⊆ B) (hx : 0≤x) (hxy : x≤y) :
    mix B A x ⊆ mix B A y := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  rcases eq_or_lt_of_le (hx.trans hxy) with h|h
  · rw [show x=y by linarith]
    exact add_mem_add (smul_mem_smul_set hp) (smul_mem_smul_set hq)
  have hd := div_nonneg hx h.le
  have he := sub_nonneg.mpr ((div_le_one h).mpr hxy)
  refine ⟨_,⟨_,hb hp (hs hq) hd he (by ring),rfl⟩,_,⟨q,hq,rfl⟩,?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul,mul_div_cancel₀ _ h.ne',
    show y*(1-x/y)+(1-y)=1-x by field_simp]

theorem mid_between (hb : Convex ℝ B) (hs : A ⊆ B) (hx : 0≤x) (hx' : x≤1) :
    A ⊆ mix B A x ∧ mix B A x ⊆ B := by
  constructor
  · intro p hp
    refine ⟨_,⟨p,hs hp,rfl⟩,_,⟨p,hp,rfl⟩,?_⟩
    dsimp only
    rw [← add_smul,add_sub_cancel,one_smul]
  rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  exact hb hp (hs hq) hx (sub_nonneg.mpr hx') (by ring)

theorem bridge_mono (ha : Convex ℝ A) (hb : Convex ℝ B) (hs : A ⊆ B) :
    Monotone (bridge A B) := by
  have ho (z : ℝ) (hz : 1<z) : B ⊆ erosion B A z⁻¹ := by
    intro p hp q hq
    exact hb hp (hs hq) (inv_pos.mpr (zero_lt_one.trans hz)).le
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz.le)) (by ring)
  intro x y h
  unfold bridge
  split_ifs <;>
    first
      | linarith
      | exact left_mono ha (by linarith) (by linarith) h
      | exact right_mono hb hs (by linarith) h
      | exact mid_mono hb hs (by linarith) h
      | exact inter_subset_left.trans (hs.trans (ho _ (by linarith)))
      | exact inter_subset_left.trans (mid_between hb hs (by linarith) (by linarith)).1
      | exact (mid_between hb hs (by linarith) (by linarith)).2.trans (ho _ (by linarith))

end Planar.NA
