import LPRealize

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Data
variable (M : Data μ)
def lin (ω : Ω) (x y a b : E) :=
  M.r ω * x.1 - M.l ω * y.1 +
    (up a - M.U.τ ω * a.1) * M.U.m ω + (down b - M.D.τ ω * b.1) * M.D.m ω

def goods (M : Data μ) (ω : Ω) :=
  0 ≤ M.l ω ∧ 0 ≤ M.r ω ∧ 0 ≤ M.U.m ω ∧ 0 ≤ M.D.m ω

theorem ae_goods : ∀ᵐ ω ∂μ, M.goods ω := by
  filter_upwards [M.nl,M.nr,M.U.nn,M.D.nn] with ω hl hr hu hd
  exact ⟨hl,hr,hu,hd⟩

theorem bound (hA : Body A) {ω : Ω} (hg : M.goods ω)
    {x y a b : E} (hx : x∈A) (hy : y∈A) (ha : a∈A) (hb : b∈A) :
    M.lin ω x y a b ≤ M.obs A ω := by
  obtain ⟨W,hW⟩ := hA.selects
  obtain ⟨P⟩ := face_exists hA.compact hA.convex hA.nonempty up
  rw [obs,Chain.density,Chain.density,roof_eq hW.1,roof_eq hW.2,
    (range_eq P).1,(range_eq P).2]
  exact add_le_add (add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left (P.support x hx).2 hg.2.1)
    (mul_le_mul_of_nonneg_left (P.support y hy).1 hg.1))
    (mul_le_mul_of_nonneg_right ((hW.1 _).2 a ha) hg.2.2.1))
    (mul_le_mul_of_nonneg_right ((hW.2 _).2 b hb) hg.2.2.2)

theorem att (hA : Body A) (ω : Ω) :
    ∃ x∈A, ∃ y∈A, ∃ a∈A, ∃ b∈A, M.lin ω x y a b = M.obs A ω := by
  obtain ⟨W,hW⟩ := hA.selects
  obtain ⟨P⟩ := face_exists hA.compact hA.convex hA.nonempty up
  obtain ⟨x,hx,ex,_⟩ := P.att _ (right_mem_Icc.mpr P.lr)
  obtain ⟨y,hy,ey,_⟩ := P.att _ (left_mem_Icc.mpr P.lr)
  refine ⟨x,hx,y,hy,_,(hW.1 (M.U.τ ω)).1,_,(hW.2 (M.D.τ ω)).1,?_⟩
  rw [obs,Chain.density,Chain.density,roof_eq hW.1,roof_eq hW.2,
    (range_eq P).1,(range_eq P).2,lin,ex,ey]

theorem nonneg (hA : Body A) (h₀ : (0:E)∈A) {ω : Ω} (hg : M.goods ω) :
    0 ≤ M.obs A ω := by
  simpa [lin] using M.bound hA hg h₀ h₀ h₀ h₀

theorem inclusion {B : Set E} {R : ℝ} (hA : Body A) (hB : Body B)
    (hr : 0 ≤ R) (h : A ⊆ R • B) {ω : Ω} (hg : M.goods ω) :
    M.obs A ω ≤ R*M.obs B ω := by
  obtain ⟨x,hx,y,hy,a,ha,b,hb,he⟩ := M.att hA ω
  obtain ⟨x',hx',rfl⟩ := h hx
  obtain ⟨y',hy',rfl⟩ := h hy
  obtain ⟨a',ha',rfl⟩ := h ha
  obtain ⟨b',hb',rfl⟩ := h hb
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (M.bound hB hg hx' hy' ha' hb') hr)
  exact le_of_eq (by simp only [lin,map_smul,Prod.smul_fst,smul_eq_mul];ring)
end Data

end Planar.LP
