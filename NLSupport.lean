import NAMono

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

abbrev Form (n : ℕ) := Space n →L[ℝ] ℝ

def ht (A : Set (Space n)) (L : Form n) := sSup (L '' A)

theorem attain (hA : PR.Solid A) (L : Form n) : ∃ p∈A, L p=ht A L := by
  obtain ⟨p,hp,hmax⟩ := hA.compact.exists_isMaxOn hA.nonempty L.continuous.continuousOn
  refine ⟨p,hp,Eq.symm (IsGreatest.csSup_eq ⟨⟨p,hp,rfl⟩,?_⟩)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hmax hx

theorem le_ht (hA : PR.Solid A) (hp : p∈A) (L : Form n) : L p≤ht A L :=
  le_csSup (hA.compact.image L.continuous).bddAbove (mem_image_of_mem L hp)

theorem ht_mono (hA : PR.Solid A) (hB : PR.Solid B) (h : A⊆B) (L : Form n) :
    ht A L ≤ ht B L := by
  obtain ⟨p,hp,he⟩ := attain hA L
  exact he ▸ le_ht hB (h hp) L

theorem hahn (ha : IsCompact A) (ca : Convex ℝ A)
    (hp : ∀ L : Form n, ∃ q∈A, L p≤L q) : p∈A := by
  by_contra he
  obtain ⟨L,c,hp',hq⟩ := geometric_hahn_banach_point_closed ca ha.isClosed he
  obtain ⟨q,hq',hle⟩ := hp (-L)
  exact not_le.mpr (hp'.trans (hq _ hq')) (neg_le_neg_iff.mp hle)

theorem from_ht (hA : PR.Solid A) (hp : ∀ L : Form n, L p≤ht A L) : p∈A := by
  apply hahn hA.compact hA.convex
  intro L
  obtain ⟨q,hq,he⟩ := attain hA L
  exact ⟨q,hq,he.symm ▸ hp L⟩

theorem erosion_iff (hA : PR.Solid A) (hB : PR.Solid B) (hr : 1<r) :
    p∈erosion A B r⁻¹ ↔ ∀ L : Form n, L p ≤ r * ht A L + (1-r) * ht B L := by
  have hr' := zero_lt_one.trans hr
  constructor
  · intro hp L
    obtain ⟨q,hq,he⟩ := attain hB L
    have h := le_ht hA (hp q hq) L
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he] at h
    have hh := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hr'.ne',← mul_assoc,mul_sub,mul_one,
      mul_inv_cancel₀ hr'.ne'] at hh
    linarith
  intro hp q hq
  apply from_ht hA
  intro L
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hr'.ne',← mul_assoc,mul_sub,mul_one,
    mul_inv_cancel₀ hr'.ne']
  linarith only [hp L,mul_le_mul_of_nonneg_left (le_ht hB hq L) (sub_nonneg.mpr hr.le)]

end Planar.NL
