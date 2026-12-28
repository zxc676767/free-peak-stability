import JSBudget
import JGTVSecant
import BPLaplace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

variable {m : ℕ}
def raw (m : ℕ) (s u v x : ℝ) := Real.exp (-x)*(T s x)^m*q u v x

theorem raw_moment (hs : 0<1+(m:ℝ)*s) (h : Roots 2 s u v) :
    IntegrableOn (raw m s u v) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), raw m s u v x) =
      moment m (T s) 0 * ((Center.mu 2 s-Center.mu m s)^2-(sigma2 2 s-sigma2 m s)) := by
  let f := fun (i : ℕ) (x : ℝ) => Real.exp (-x)*T s x^m*x^i
  have hi {i} (he : i≤2) : IntegrableOn (f i) (Ioi 0) := ref_int hs he
  have hu := hi (le_refl 2)
  have hv := hi (by norm_num : 1≤2)
  have hw := hi (by norm_num : 0≤2)
  have he : raw m s u v = fun x => f 2 x-(u+v)*f 1 x+u*v*f 0 x := by
    ext x
    unfold raw q f
    ring
  rw [he]
  refine ⟨(hu.sub (hv.const_mul _)).add (hw.const_mul _),?_⟩
  have hh : IntegrableOn (fun x => f 2 x-(u+v)*f 1 x) (Ioi 0) :=
    hu.sub (hv.const_mul (u+v))
  rw [integral_add hh (hw.const_mul _),integral_sub hu
    (hv.const_mul _),integral_const_mul,integral_const_mul]
  change moment m (T s) 2-(u+v)*moment m (T s) 1+u*v*moment m (T s) 0=_
  rw [← ref_avg hs,← ref_var hs,h.sum,h.prod,BP.var,BP.avg]
  have hp := mass_pos (T_arc s) hs
  field_simp
  ring

theorem reference (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    (∫ x in Ioi (0:ℝ), raw 2 s u v x)=0 ∧
    (∫ x in Ioi (0:ℝ), raw 1 s u v x)=0 ∧
    (∫ x in Ioi (0:ℝ), raw 0 s u v x)=moment 2 (T s) 0 := by
  rw [(raw_moment hs h).2,(raw_moment (smaller hs (by decide : 1≤2)) h).2,
    (raw_moment (smaller hs (by decide : 0≤2)) h).2]
  have hI : Finset.Icc (1:ℕ) 2 = {1,2} := by decide
  rw [J_product hs,J_product (smaller hs (by decide : 0≤2))]
  norm_num [hI,Center.mu,sigma2,Nat.factorial]
  have ha : 0<1+s := by simpa using smaller hs (by decide : 1≤2)
  have hb : 0<1+2*s := by simpa using hs
  field_simp
  ring

end Planar.LA
