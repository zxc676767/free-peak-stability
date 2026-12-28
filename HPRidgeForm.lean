import HPPlaneForm
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}
namespace Form
variable (A : Form V)

def ridge (K : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun W := A.B W K • A.B K - A.B W
  map_add' W Z := by simp only [map_add,LinearMap.add_apply,add_smul]; abel
  map_smul' t W := by
    simp only [map_smul,LinearMap.smul_apply,smul_sub,smul_eq_mul,mul_smul,RingHom.id_apply]

def orth (K W : V) := W - A.B W K • K

theorem ridge_formula (K W Z : V) : A.ridge K W Z = A.B W K * A.B Z K - A.B W Z := by
  change (A.B W K • A.B K - A.B W) Z = _
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,A.symm K Z]

theorem ridge_symm (K W Z : V) : A.ridge K W Z = A.ridge K Z W := by
  rw [A.ridge_formula,A.ridge_formula,mul_comm,A.symm Z W]

theorem orth_tang (hk : A.B K K=1) (W : V) : A.B (A.orth K W) K=0 := by
  simp [orth,hk]

theorem ridge_orth (K W Z : V) : A.ridge K W Z = -A.B (A.orth K W) Z := by
  rw [A.ridge_formula,orth,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,A.symm K Z];ring

theorem ridge_diag (hk : A.B K K=1) (W Z : V) :
    A.ridge K W Z = -A.B (A.orth K W) (A.orth K Z) := by
  rw [A.ridge_orth,show A.orth K Z=Z-A.B Z K • K from rfl,
    map_sub,map_smul,A.orth_tang hk W,smul_zero,sub_zero]

theorem ridge_psd (hk : A.B K K=1) (W : V) : 0 ≤ A.ridge K W W := by
  rw [A.ridge_diag hk]
  exact neg_nonneg.mpr (A.tangent hk (A.orth_tang hk W))

theorem ridge_kernel (hk : A.B K K=1) (W : V) :
    A.ridge K W W=0 ↔ A.Radical (A.orth K W) := by
  rw [A.ridge_diag hk,neg_eq_zero]
  exact A.null_iff hk (A.orth_tang hk W)

theorem ridge_ker_iff (hk : A.B K K=1) (W : V) :
    A.ridge K W W=0 ↔ W ∈ LinearMap.ker (A.ridge K) := by
  refine ⟨fun h => LinearMap.mem_ker.mpr ?_,fun h => ?_⟩
  · ext Z
    rw [A.ridge_orth,(A.ridge_kernel hk W).mp h Z,neg_zero]
    rfl
  rw [LinearMap.mem_ker.mp h]
  rfl

theorem null_space (hk : A.B K K=1) (W : V) :
    A.ridge K W W = 0 ↔ ∃ t : ℝ, A.Radical (W-t • K) := by
  refine ⟨fun h => ⟨_,(A.ridge_kernel hk W).mp h⟩,?_⟩
  rintro ⟨t,ht⟩
  have he := ht K
  simp [hk] at he
  rw [A.ridge_kernel hk,orth,sub_eq_zero.mp he]
  exact ht

theorem repr [FiniteDimensional ℝ V] (hk : A.B K K = 1)
    (L : V →ₗ[ℝ] ℝ) (hl : L K = 0) (hr : ∀ W, A.Radical W → L W = 0) :
    ∃ P : V, ∀ W, L W=A.ridge K W P := by
  have hm : L ∈ (LinearMap.ker (A.ridge K)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro W hw
    obtain ⟨t,ht⟩ := (A.null_space hk W).mp ((A.ridge_ker_iff hk W).mpr hw)
    simpa [hl] using hr _ ht
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hm
  obtain ⟨P,hp⟩ := hm
  exact ⟨P,fun W => by rw [← hp];rfl⟩

end Form

end Planar.HP
