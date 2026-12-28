import BEFResult
import ONPath
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEG
open Dimension NP NJ NI
variable {n : ℕ} {ι : Type} {L : ι → Dual (n+1)}
    {A B : Set (Space (n+1))} {h w : ι → ℝ} {i : ι} {t : ℝ}

variable (H : ON.Fan A B L h w)
include H

theorem cell_add (ht : 0≤t) : cell L (h+t • w) = A+t • B := by
  simpa only [one_smul] using H.combined 1 t zero_le_one ht (by positivity)

theorem facets (ht : 0<t) (i : ι) : Facet L (h+t • w) i := by
  have hp : 0<1+t := by positivity
  have hs : t/(1+t)∈Ioo (0:ℝ) 1 := ⟨div_pos ht hp,(div_lt_one hp).mpr (by linarith)⟩
  have he : h+t • w=(1+t) • ON.offset h w (t/(1+t)) := by
    rw [ON.offset,smul_add,smul_smul,smul_smul,mul_sub,mul_one,
      mul_div_cancel₀ _ hp.ne',show 1+t-t=1 by ring,one_smul]
  rw [he]
  obtain ⟨x,hx,hx'⟩ := H.face _ hs i
  refine ⟨(1+t) • x,by rw [map_smul,hx];rfl,?_⟩
  intro j hj
  rw [map_smul]
  exact mul_lt_mul_of_pos_left (hx' j hj) hp

theorem bounds (i : ι) : supVal A (L i)=h i ∧ supVal B (L i)=w i := by
  obtain ⟨x,hx,hx',_⟩ := sup_bound H.left (L i)
  obtain ⟨y,hy,hy',_⟩ := sup_bound H.right (L i)
  have hu : supVal A (L i)≤h i := hx'.trans_le ((show x∈cell L h by rwa [H.endpoints.1]) i)
  have hv : supVal B (L i)≤w i := hy'.trans_le ((show y∈cell L w by rwa [H.endpoints.2]) i)
  obtain ⟨z,he,hj⟩ := facets H zero_lt_one i
  have hz : z∈A+(1:ℝ) • B := by
    rw [←cell_add H zero_le_one]
    intro j
    by_cases hji : j=i
    · subst j;exact he.le
    exact (hj j hji).le
  obtain ⟨_,_,he',hmax⟩ := sup_bound (BEF.sum_solid H.left H.right zero_le_one) (L i)
  have hl := (hmax z hz).trans_eq he'.symm
  rw [he,BEF.support H.left H.right zero_le_one] at hl
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] at hl
  constructor <;> linarith only [hl,hu,hv]

theorem mass_add (ht : 0≤t) (F : NN.Frame (L i)) :
    BEF.mass (A+t • B) F=F.area (h+t • w) := by
  rw [←cell_add H ht]
  apply BEF.mass_cell
  rw [cell_add H ht,BEF.support H.left H.right ht,(bounds H i).1,(bounds H i).2]
  rfl

theorem mass_left (F : NN.Frame (L i)) : BEF.mass A F=F.area h := by
  rw [←H.endpoints.1]
  apply BEF.mass_cell
  rw [H.endpoints.1,(bounds H i).1]

theorem mass_right (F : NN.Frame (L i)) : BEF.mass B F=F.area w := by
  rw [←H.endpoints.2]
  apply BEF.mass_cell
  rw [H.endpoints.2,(bounds H i).2]

theorem polynomial (F : NN.Frame (L i)) :
    ∃ P : Polynomial ℝ, P.natDegree≤n ∧ ∀ t≥0, P.eval t=F.area (h+t • w) := by
  obtain ⟨P,hP,he⟩ := BEF.polynomial H.left H.right F
  exact ⟨P,hP,fun t ht => (he _ ht).trans (mass_add H ht F)⟩

theorem atom (hn : 0<n) (F : NN.Frame (L i)) :
    ∃ d : ℝ, 0≤d ∧
      Tendsto (fun t : ℝ => (F.area (h+t • w)-F.area h)/t) (𝓝[>] 0) (𝓝 d) ∧
      (0<F.area h → (n:ℝ)*(F.area w/F.area h)^(1/(n:ℝ))*F.area h≤d) := by
  obtain ⟨d,hd,hl,hb⟩ := BEF.atom hn H.left H.right F
  rw [mass_left H F,mass_right H F] at hb
  refine ⟨d,hd,hl.congr' ?_,hb⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mass_add H (show 0<t from ht).le F,mass_left H F]

end Planar.BEG
