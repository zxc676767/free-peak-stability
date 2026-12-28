import BDWDefect
import BAPSection
import HGHom
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDT
open Dimension NP NI BCW BDW BAP HG BL
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

/-- Exact wall speeds in the chart of a translated and rescaled section. -/
def moving (l : ι → Dual (n+1)) (h g : ι → ℝ) (β : ℝ) (x : Space (n+1)) (u d : ℝ) :=
  fun i => (g i-l i x-β*h i)*(u+β*d)⁻¹

theorem cancel (A : Set (Space (n+1))) (x : Space (n+1)) (hr : 0<r) :
    shell {y | r • y + x ∈ A} x r = A := by
  ext w
  rw [shell_iff hr,mem_setOf_eq,smul_inv_smul₀ hr.ne',sub_add_cancel]

theorem scale_add (K P : Set (Space (n+1))) (hu : 0<u) (d : ℝ) :
    u • K + d • P = shell (K+(d/u) • P) 0 u := by
  ext y
  rw [shell_iff hu,sub_zero]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    rw [smul_add,inv_smul_smul₀ hu.ne',smul_smul,←div_eq_inv_mul]
    exact ⟨_,ha,_,Set.smul_mem_smul_set hb,rfl⟩
  intro hy
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩ := hy
  refine ⟨_,Set.smul_mem_smul_set ha,_,Set.smul_mem_smul_set hb,?_⟩
  have he' := congrArg (fun w => u • w) he
  simpa only [smul_add,smul_smul,mul_div_cancel₀ _ hu.ne',mul_inv_cancel₀ hu.ne',one_smul] using he'

omit [Fintype ι] in
theorem scale_wall (l : ι → Dual (n+1)) (h g : ι → ℝ) (x : Space (n+1))
    (hu : 0<u) (hr : 0<u+β*d) :
    shell (body l h (moving l h g β x u d) d) (d • x) (u+β*d) =
    shell (body l h g (d/u)) 0 u := by
  have he : body l h (moving l h g β x u d) d =
      {y | (u+β*d) • y+d • x ∈ shell (body l h g (d/u)) 0 u} := by
    ext y
    rw [mem_setOf_eq,shell_iff hu,sub_zero,BDW.row,BDW.row]
    apply forall_congr'
    intro i
    simp only [moving,map_smul,map_add,smul_eq_mul]
    field_simp
    rw [le_div_iff₀ hr,div_le_div_iff_of_pos_right hu]
    constructor <;> intro H <;> linarith only [H]
  rw [he,cancel _ _ hr]

omit [Fintype ι] in
theorem identity (hf : Facets K l h m) (hp : PR.Solid P)
    (hg : ∀ i,g i=supVal P (l i)) (x : Space (n+1))
    (hu : 0<u) (hd : 0<d) (hr : 0<u+β*d) :
    u^(n+1)*volume.real (body l h g (d/u) \ (K+(d/u) • P)) =
    (u+β*d)^(n+1)*delta (pull K P u d (u+β*d) x) (body l h (moving l h g β x u d) d) := by
  obtain ⟨_,_,hs⟩ := BDW.sandwich hf hp hg
  have hi := (hs _ (div_pos hd hu)).2.2
  rw [←delta_shell _ _ (d • x) hr,scale_wall l h g x hu hr,pull,cancel _ _ hr,
    scale_add K P hu d,delta_shell _ _ 0 hu,delta,diff_eq_empty.mpr hi,measureReal_empty,zero_add]

end Planar.BDT
