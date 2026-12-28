import FGReference
import OPShape
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}


/-- Lifted monomials tested against the centered variance quadratic. -/
def raw (m : ℕ) (s u v x : ℝ) := Real.exp (-x)*T s x^m*q u v x

theorem test (hs : 0<1+(m:ℝ)*s) (h : Roots n s u v) :
    IntegrableOn (raw m s u v) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), raw m s u v x) = FG.Q n s (FG.J m s) := by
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
  rw [h.sum,h.prod]
  rfl

theorem moments (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    (∫ x in Ioi (0:ℝ), raw (m+2) s u v x)=0 ∧
    (∫ x in Ioi (0:ℝ), raw (m+1) s u v x)=0 ∧
    (∫ x in Ioi (0:ℝ), raw m s u v x)=
      2*FG.J (m+2) s 0/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) := by
  have h₁ := smaller hs (Nat.le_succ (m+1))
  have h₀ := smaller h₁ (Nat.le_succ m)
  obtain ⟨_,_,hp,hq,hr⟩ := FG.J_rules hs
  rw [(test hs h).2,(test h₁ h).2,(test h₀ h).2]
  refine ⟨hp,hq,?_⟩
  rw [eq_div_iff (by positivity)]
  linarith only [hr]

def kernel (m : ℕ) (s u v y : ℝ) :=
  Real.exp (-y)*T s y^m*((T s y-T s u)*(T s y-T s v))*q u v y

theorem kernel_integral (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    IntegrableOn (kernel m s u v) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), kernel m s u v x) =
      T s u*T s v*(2*FG.J (m+2) s 0/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))) := by
  have h₁ := smaller hs (Nat.le_succ (m+1))
  have h₀ := smaller h₁ (Nat.le_succ m)
  have hi := (test hs h).1
  have hj := (test h₁ h).1
  have hk := (test h₀ h).1
  have he : kernel m s u v = (fun x => raw (m+2) s u v x-(T s u+T s v)*raw (m+1) s u v x+
      (T s u*T s v)*raw m s u v x) := by
    ext x
    unfold kernel raw
    ring
  have hh : IntegrableOn (fun x => raw (m+2) s u v x-(T s u+T s v)*raw (m+1) s u v x) (Ioi 0) :=
    hi.sub (hj.const_mul _)
  obtain ⟨ha,hb,hc⟩ := moments hs h
  rw [he]
  refine ⟨hh.add (hk.const_mul _),?_⟩
  rw [integral_add hh (hk.const_mul _),integral_sub hi (hj.const_mul _),
    integral_const_mul,integral_const_mul,ha,hb,hc]
  ring

end Planar.OT