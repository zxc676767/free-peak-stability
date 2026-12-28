import LJAverage
import LJLine
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
open KD (frac ratio_in)
variable {a b : ℝ}
def Bound (S : Base n) (f : Space n × Space n → ℝ) (a : ℝ) := Integrable f (π₂ S) ∧ (∫ p, f p ∂π₂ S) ≤ a

variable {f g : Space n × Space n → ℝ} {m i : ℕ}

theorem Bound.add (hf : Bound S f a) (hg : Bound S g b) :
    Bound S (fun p => f p + g p) (a+b) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1];exact add_le_add hf.2 hg.2⟩

theorem Bound.sum {f : ℕ → Space n × Space n → ℝ} (h : ∀ i ≤ m, Bound S (f i) a) :
    Bound S (fun p => ∑ i ∈ Finset.range (m+1), f i p) (((m:ℝ)+1)*a) := by
  have hu (i : ℕ) (hi : i ∈ Finset.range (m+1)) := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine ⟨integrable_finset_sum _ fun i hi => (hu i hi).1,?_⟩
  rw [integral_finset_sum _ (fun i hi => (hu i hi).1)]
  refine (Finset.sum_le_sum (fun i hi => (hu i hi).2)).trans_eq ?_
  simp

theorem avg_P (h : Integrable W (μ S)) (hi : i ≤ m+2) :
    Integrable (fun z => W (P m i z)) (π₂ S) := avg_integrable h (ratio_in hi)

theorem step_bound (hw : Integrable W (μ S)) (hn : ∀ x ∈ S.carrier, 0 ≤ W x) (m : ℕ) :
    Bound S (fun d => 2*(step W m 0 d - step W m (m+1) d))
      (8*2^n/((m:ℝ)+2)*(∫ x, W x ∂μ S)) := by
  have hi (i : ℕ) (he : i ≤ m+2) := avg_P hw he
  have h0 := hi 0 (by omega)
  have h1 := hi 1 (by omega)
  have h2 := hi (m+1) (by omega)
  have h3 := hi (m+2) le_rfl
  have he : frac m (m+1) = 1-1/((m:ℝ)+2) := by
    unfold frac; push_cast; field_simp;ring
  have he' : frac m 1 = 1/((m:ℝ)+2) := by simp [frac]
  have hl : 1/((m:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])
  have ha := avg_le_small hw hn (ratio_in (show 1 ≤ m+2 by omega)) (by rwa [he'])
  have hb := avg_le_end hw hn (ratio_in (show m+1 ≤ m+2 by omega)) (by rwa [he,sub_sub_cancel])
  refine ⟨((h1.sub h0).sub (h3.sub h2)).const_mul _,?_⟩
  have hst : Integrable (fun z => W (P m 1 z)-W (P m 0 z)) (π₂ S) := h1.sub h0
  have hen : Integrable (fun z => W (P m (m+2) z)-W (P m (m+1) z)) (π₂ S) := h3.sub h2
  unfold step
  rw [integral_const_mul,integral_sub hst hen,integral_sub h1 h0,
    integral_sub h3 h2]
  simp_rw [mesh_first,mesh_last]
  rw [avg_fst hw,avg_snd hw]
  unfold P blend
  rw [he,he']
  rw [he'] at ha
  rw [he] at hb
  rw [show 8*2^n/((m:ℝ)+2) = 8*2^n*(1/((m:ℝ)+2)) by ring]
  rw [sub_sub_cancel] at hb ⊢
  linarith only [ha,hb]
end Planar.LJ
