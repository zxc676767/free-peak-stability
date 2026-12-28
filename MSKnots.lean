import MTCommon

/-! A positive-negative-positive triple consumes an interior knot.
Endpoint losses use the monotonicity of R/t and of R, respectively. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def Form (I : Set ℝ) (S : ℝ → ℝ) (a c : ℝ) (A : Finset ℝ) :=
  ∃ u : ℝ → ℝ, ∀ t ∈ I, S t = a + c*t + ∑ p ∈ A, u p * min t p

variable {a c : ℝ} {A : Finset ℝ}

theorem Form.first (h : Form I S 0 c A) (hd : Dom I) (hr : Adm I R)
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) (hl : R x < S x) (hh : S y < R y) :
    ∃ p ∈ A, p < y := by
  by_contra! hn
  obtain ⟨u,hs⟩ := h
  have h₀ : x*S y = y*S x := by
    rw [hs _ hy,hs _ hx,zero_add,zero_add,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · ring
    apply Finset.sum_congr rfl
    intro p hp
    rw [min_eq_left (hn p hp),min_eq_left (hxy.le.trans (hn p hp))]
    ring
  have h₁ := mul_lt_mul_of_pos_left hl (hd.pos _ hy)
  have h₂ := mul_lt_mul_of_pos_left hh (hd.pos _ hx)
  linarith only [h₀,h₁,h₂,hr.ratio hd hx hy hxy]

theorem Form.last (h : Form I S a 0 A) (hr : Adm I R)
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) (hh : S x < R x) (hl : R y < S y) :
    ∃ p ∈ A, x < p := by
  by_contra! hn
  obtain ⟨u,hs⟩ := h
  have h₀ : S x = S y := by
    rw [hs _ hx,hs _ hy,zero_mul,zero_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [min_eq_right (hn p hp),min_eq_right ((hn p hp).trans hxy.le)]
  linarith only [hh,hl,h₀,hr.mono hx hy hxy.le]

theorem Form.chord (h : Form I S a c A)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z)
    (hn : ∀ p ∈ A, x < p → z ≤ p) :
    (z-y)*S x + (y-x)*S z = (z-x)*S y := by
  obtain ⟨u,hs⟩ := h
  rw [hs _ hx,hs _ hy,hs _ hz,mul_add (z-y),mul_add (y-x),mul_add (z-x),
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,add_add_add_comm]
  congr 1
  · ring
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rcases le_or_gt p x with hl|hl
  · rw [min_eq_right hl,min_eq_right ((hl.trans hxy.le).trans hyz.le),
      min_eq_right (hl.trans hxy.le)]
    ring
  have h₀ := hn _ hp hl
  rw [min_eq_left hl.le,min_eq_left h₀,min_eq_left (hyz.le.trans h₀)]
  ring

theorem Form.triple (h : Form I S a c A) (hr : Adm I R)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z)
    (h₁ : S x < R x) (h₂ : R y < S y) (h₃ : S z < R z) :
    ∃ p ∈ A, x < p ∧ p < z := by
  by_contra! hn
  have h₀ := h.chord hx hy hz hxy hyz hn
  have hp := sub_pos.mpr (hxy.trans hyz)
  have he := hr.conc.2 hx hz (div_pos (sub_pos.mpr hyz) hp).le (div_pos (sub_pos.mpr hxy) hp).le
    (by rw [← add_div,div_eq_iff hp.ne']; ring)
  simp only [smul_eq_mul] at he
  rw [show (z-y)/(z-x)*x + (y-x)/(z-x)*z = y by field_simp; ring,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀' hp] at he
  linarith only [h₀,he,mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hyz),
    mul_lt_mul_of_pos_left h₂ hp,mul_lt_mul_of_pos_left h₃ (sub_pos.mpr hxy)]

end Planar.MT
