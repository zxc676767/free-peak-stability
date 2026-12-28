import HGBase
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

open scoped NNReal RealInnerProductSpace

def foot (p : Space n → Space n) (V : Set (Space n)) : Prop :=
  ∀ x, p x ∈ V ∧ ∀ y ∈ V, ⟪x-p x, y-p x⟫ ≤ 0

theorem foot_exists (hne : V.Nonempty) (hc : IsCompact V) (hv : Convex ℝ V) :
    ∃ p, foot p V := by
  choose p hp hproj using exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv
  exact ⟨p,fun x => ⟨hp x,(norm_eq_iInf_iff_real_inner_le_zero hv (hp x)).mp (hproj x)⟩⟩

variable {p : Space n → Space n}

theorem foot.monotone (hp : foot p V) (x y : Space n) :
    0 ≤ ⟪x-y,p x-p y⟫ := by
  have h₁ := (hp x).2 _ (hp y).1
  have h₂ := (hp y).2 _ (hp x).1
  rw [← neg_sub (p x) (p y),inner_neg_right] at h₁
  have he : x-y = (x-p x)-(y-p y)+(p x-p y) := by abel
  rw [he,inner_add_left,inner_sub_left]
  linarith only [h₁,h₂,real_inner_self_nonneg (x:=p x-p y)]

def retract (p : Space n → Space n) (u : ℝ) (x : Space n) := u • x + (1-u) • p x

theorem foot.lower (hp : foot p V) (hu : u≤1) (x y : Space n) :
    u*dist x y ≤ dist (retract p u x) (retract p u y) := by
  rw [dist_eq_norm,dist_eq_norm]
  rcases eq_or_ne x y with rfl|hne
  · simp
  have hl := real_inner_le_norm (x-y) (retract p u x-retract p u y)
  have he : retract p u x-retract p u y = u • (x-y)+(1-u) • (p x-p y) := by
    rw [retract,retract,smul_sub,smul_sub]; abel
  have hi : ⟪x-y,retract p u x-retract p u y⟫ =
      u*‖x-y‖^2 + (1-u)*⟪x-y,p x-p y⟫ := by
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [hi] at hl
  apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hu) (hp.monotone x y)]

theorem foot.anti (hp : foot p V) (hu : 0<u) (hu' : u≤1) :
    AntilipschitzWith (⟨u⁻¹,(inv_pos.mpr hu).le⟩ : ℝ≥0) (retract p u) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  change dist x y ≤ u⁻¹ * _
  rw [← div_eq_inv_mul,le_div_iff₀ hu,mul_comm]
  exact hp.lower hu' x y

theorem foot.outside (hp : foot p V) (hu : 0<u)
    (hm : ∀ x∈U, ∀ y∈V, u • x + (1-u) • y ∈ W) :
    U \ W ⊆ (retract p u) ⁻¹' (W \ V) := by
  intro x hx
  refine ⟨hm x hx.1 (p x) (hp x).1,?_⟩
  intro h
  have hi := (hp x).2 _ h
  have he : retract p u x - p x = u • (x-p x) := by
    rw [retract,sub_smul,one_smul,smul_sub]; abel
  rw [he,real_inner_smul_right] at hi
  have hx' : x-p x = 0 := real_inner_self_nonpos.mp (nonpos_of_mul_nonpos_right hi hu)
  have hg := hm x hx.1 (p x) (hp x).1
  rw [← sub_eq_zero.mp hx',← add_smul,add_sub_cancel,one_smul] at hg
  exact hx.2 hg

end Planar.HG
