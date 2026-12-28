import MTBase

/-! Alternating samples count strict sign changes, ignoring zeros. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def lit (D : ℝ → ℝ) (b : Bool) (x : ℝ) : Prop := if b then 0 < D x else D x < 0

def Chain (I : Set ℝ) (D : ℝ → ℝ) : ℕ → Bool → ℝ → Prop
  | 0,b,x => x ∈ I ∧ lit D b x
  | m+1,b,x => x ∈ I ∧ lit D b x ∧ ∃ y, y < x ∧ Chain I D m (!b) y

theorem Chain.mem (h : Chain I D m b x) : x ∈ I := by cases m <;> exact h.1
theorem Chain.sign (h : Chain I D m b x) : lit D b x := by
  cases m with
  | zero => exact h.2
  | succ => exact h.2.1

theorem Chain.add (h : Chain I D m b x) (hy : y ∈ I) (hxy : x < y)
    (hs : lit D (!b) y) : Chain I D (m+1) (!b) y :=
  ⟨hy,hs,x,hxy,by simpa using h⟩

theorem Chain.mono (h : Chain I D m b x) (hi : I ⊆ J) : Chain J D m b x := by
  induction m generalizing x b with
  | zero => exact ⟨hi h.1,h.2⟩
  | succ m ih =>
    obtain ⟨hx,hs,y,hy,hh⟩ := h
    exact ⟨hi hx,hs,y,hy,ih hh⟩

theorem Chain.cut (h : Chain I D m b x) (hx : x < z) : Chain (I ∩ Iio z) D m b x := by
  induction m generalizing x b with
  | zero => exact ⟨⟨h.1,hx⟩,h.2⟩
  | succ m ih =>
    obtain ⟨h₀,hs,y,hy,hh⟩ := h
    exact ⟨⟨h₀,hx⟩,hs,y,hy,ih hh (hy.trans hx)⟩

theorem lit.ne (h : lit D b x) : D x ≠ 0 := by
  cases b <;> simp only [lit,↓reduceIte,Bool.false_eq_true] at h
  · exact h.ne
  exact h.ne'

theorem lit.not (h : lit D b x) : ¬ lit D (!b) x := by
  cases b <;> simp [lit] at * <;> linarith

theorem lit.cases (hx : D x ≠ 0) (b : Bool) : lit D b x ∨ lit D (!b) x := by
  cases b <;> simp [lit] <;> rcases lt_or_gt_of_ne hx with h|h <;> tauto

theorem chain_max (hd : ∃ x ∈ I, D x ≠ 0)
    (hb : ∀ {m b x}, Chain I D m b x → m ≤ j) :
    ∃ m b x, Chain I D m b x ∧ ∀ {d y}, ¬Chain I D (m+1) d y := by
  let P := fun m => ∃ b x, Chain I D m b x
  obtain ⟨x,hx,he⟩ := hd
  have hz : P 0 := by
    rcases lit.cases he true with h|h
    · exact ⟨true,x,hx,h⟩
    exact ⟨false,x,hx,h⟩
  have hi (i) (h : P i) : i ≤ j := by obtain ⟨_,_,h⟩ := h; exact hb h
  obtain ⟨b,y,hy⟩ := Nat.findGreatest_spec (Nat.zero_le j) hz
  refine ⟨_,b,y,hy,?_⟩
  intro d z h
  have hp : P (Nat.findGreatest P j + 1) := ⟨d,z,h⟩
  exact (Nat.not_succ_le_self _ (Nat.le_findGreatest (hi _ hp) hp)).elim

end Planar.MT
