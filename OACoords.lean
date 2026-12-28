import OARegular
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}
open KG
variable {e : E ≃L[ℝ] Space 2} {p q : E} {δ D W R : ℝ}

open NP

def point (e : E ≃L[ℝ] Space 2) (p : Dual 2) : E :=
  (p (e (1,0)),p (e (0,1)))

theorem point_cont (e : E ≃L[ℝ] Space 2) : Continuous (point e) := by
  unfold point
  fun_prop

theorem point_eq (e : E ≃L[ℝ] Space 2) (p : Dual 2) (x : E) :
    (point e p).1*x.1+(point e p).2*x.2=p (e x) := by
  have h : x.1 • ((1,0):E)+x.2 • ((0,1):E)=x := by ext <;> simp
  have ht := congrArg (fun v => p (e v)) h
  simp only [map_add,map_smul,smul_eq_mul] at ht
  unfold point
  simp only
  linarith only [ht]

theorem support (e : E ≃L[ℝ] Space 2) (p : Dual 2) (A : Set (Space 2)) :
    readout (e ⁻¹' A) (point e p) = supVal A p-p (e (anchor (e ⁻¹' A))) := by
  simp only [readout,topVal,point_eq,supVal]
  have he : (fun x => p (e x)) '' (e ⁻¹' A)=p '' A := by
    rw [← Set.image_image,Set.image_preimage_eq _ e.surjective]
  rw [he]

def drift (e : E ≃L[ℝ] Space 2) (A B : Set (Space 2)) (w : Space 2) (δ : ℝ) :=
  (2*δ)⁻¹ • (e (anchor (e ⁻¹' A))-e (anchor (e ⁻¹' B))-(2:ℝ) • w)

theorem split_change (e : E ≃L[ℝ] Space 2) (A B : Set (Space 2))
    (w : Space 2) (δ : ℝ) (p : Dual 2) :
    pairChange A B w δ p = residual e A B δ (point e p)+p (drift e A B w δ) := by
  simp only [pairChange,residual,support,drift,map_smul,map_sub,smul_eq_mul,div_eq_mul_inv]
  ring

end Planar.OA
