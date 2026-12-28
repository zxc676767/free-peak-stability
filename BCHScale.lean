import BCHHull
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


theorem smul_below (e : NI.Chart n) (A : Set (Space (n+1))) (ht : 0<t) (b : ℝ) :
    below e (t • A) b = t • below e A (b/t) := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hh⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    change (e (t • y)).1≤b at hh
    rw [map_smul,Prod.smul_fst,smul_eq_mul,mul_comm] at hh
    exact (le_div_iff₀ ht).mpr hh
  rintro ⟨y,⟨hy,hh⟩,rfl⟩
  refine ⟨Set.smul_mem_smul_set hy,?_⟩
  change (e (t • y)).1≤b
  rw [map_smul,Prod.smul_fst,smul_eq_mul,mul_comm]
  exact (le_div_iff₀ ht).mp hh

theorem scaled (h : HasDerivAt (mass e A) c 0) (ht : 0<t) :
    HasDerivAt (mass e (t • A)) (c*t^n) 0 := by
  have he : mass e (t • A) = fun b => t^(n+1)*mass e A (b/t) := by
    funext b
    rw [mass,smul_below e A ht,NI.smul_volume _ ht.le,mass]
  have hd : HasDerivAt (fun b : ℝ => b/t) (1/t) 0 := (hasDerivAt_id' _).div_const t
  have hh : HasDerivAt (mass e A) c ((fun b : ℝ => b/t) 0) := by simpa using h
  have hr := (hh.comp 0 hd).const_mul (t^(n+1))
  rw [show t^(n+1)*(c*(1/t))=c*t^n by rw [pow_succ];field_simp;ring] at hr
  rw [he]
  exact hr

end Planar.BCH
