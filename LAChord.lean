import LAArea

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

/-- A star of pairs based at the two reference levels. In particular every
pair stays a fixed distance apart even as the time window expands. -/
def Star (u v a b x y : ℝ) : Prop :=
  (a≤x ∧ x≤u ∧ y=v) ∨ (x=u ∧ v≤y ∧ y≤b)

def test (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (e x : ℝ) :=
  let W := w s (offsetF s u v f)
  volume.real (H s u v f z x)-1+e*(W x-W u)*(W x-W v)

theorem bend (hf : Law s f) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (hx : 0<x) (ht : x<t) (hy : t<y)
    (hE : e*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 ≤
      defect (H s u v f z x) (H s u v f z y)) :
    ∃ r ∈ Ioo (0:ℝ) 1, r*test s u v f z e x+(1-r)*test s u v f z e y ≤ test s u v f z e t := by
  obtain ⟨r,hr,he,hv⟩ := interpolate hf hk hc z hx ht hy
  have hh := mul_le_mul_of_nonneg_left hE (mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le))
  refine ⟨r,hr,?_⟩
  simp only [test,he]
  linarith only [hv,hh]

theorem sign_test (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (h : Roots 2 s u v) (hu : a≤u) (hv : v≤b)
    (hE : ∀ x y, Star u v a b x y →
      e*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 ≤
        defect (H s u v f z x) (H s u v f z y))
    (hx : 0<x) (hx' : x∈Icc a b) :
    test s u v f z e x*q u v x ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := H_unit hf (by norm_num) h.lo h.hi hk z
  have hU : test s u v f z e u=0 := by simp [test,h₁]
  have hV : test s u v f z e v=0 := by simp [test,h₂]
  unfold q
  rcases lt_trichotomy x u with hl|rfl|hl
  · obtain ⟨r,hr,hh⟩ := bend hf hk hc hx hl h.hi (hE x v (Or.inl ⟨hx'.1,hl.le,rfl⟩))
    rw [hU,hV,mul_zero,add_zero] at hh
    exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right hh hr.1)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (sub_nonpos.mpr (hl.trans h.hi).le))
  · simp
  rcases lt_trichotomy x v with ht|rfl|ht
  · obtain ⟨r,hr,hh⟩ := bend hf hk hc h.lo hl ht (hE u v (Or.inl ⟨hu,le_rfl,rfl⟩))
    rw [hU,hV,mul_zero,mul_zero,add_zero] at hh
    exact mul_nonpos_of_nonneg_of_nonpos hh
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr ht.le))
  · simp
  obtain ⟨r,hr,hh⟩ := bend hf hk hc h.lo h.hi ht (hE u x (Or.inr ⟨rfl,ht.le,hx'.2⟩))
  rw [hU,hV,mul_zero,zero_add] at hh
  exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hr.2))
    (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr ht.le))

end Planar.LA
