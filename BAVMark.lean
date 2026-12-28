import BAVCut

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

theorem zero_on_boundary (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) :
    (0:Space n)∈frontier (NJ.center (cut n ε) (mark n ε)) := by
  have h0 : (0:Space n)∈NJ.center (cut n ε) (mark n ε) := by
    change mark n ε+0∈cut n ε
    rw [add_zero];exact mark_mem hn hε
  refine ⟨subset_closure h0,?_⟩
  intro hi
  have ht : Tendsto (fun t : ℝ => t • mark n ε) (𝓝[>] 0) (𝓝 (0:Space n)) := by
    simpa only [zero_smul] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).smul
        (tendsto_const_nhds (x:=mark n ε)))
  obtain ⟨t,ht',hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  change mark n ε+t • mark n ε∈cut n ε at hh
  have hh' : total n (mark n ε+t • mark n ε)≤width n ε :=
    (le_abs_self _).trans hh.2
  rw [map_add,map_smul,smul_eq_mul,mark_total hn] at hh'
  exact (not_le.mpr (lt_add_of_pos_right _ (mul_pos ht' (width_pos hn hε)))) hh'

/-- The marked cut has one stationary supporting plane at every height,
and the opposite plane moves at twice the unmarked speed. -/
theorem marked_motion (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    {f : ℝ → Space n → ℝ} (hf : Realizes s (cut n ε) (cut n η) (mark n ε) f)
    (hτ : 0<τ) (hy : 0≤y) :
    supVal (level (f τ) y) (total n)=τ*width n η ∧
    supVal (level (f τ) y) (-total n)=2*T s y*width n ε+τ*width n η ∧
    ∀ i : Fin n,
      supVal (level (f τ) y) (axis i)=T s y*(1-width n ε/n)+τ ∧
      supVal (level (f τ) y) (-axis i)=T s y*(1+width n ε/n)+τ := by
  have h := (hf τ hτ).2.2.2.2 y hy
  refine ⟨?_,?_,fun i => ⟨?_,?_⟩⟩
  · rw [h,(diagonals hn hε).1,(diagonals hn hη).1,mark_total hn]; ring
  · rw [h,(diagonals hn hε).2,(diagonals hn hη).2,ContinuousLinearMap.neg_apply,mark_total hn]; ring
  · rw [h,(axes hn hε i).1,(axes hn hη i).1,axis_apply,mark,corner_apply,mul_one]
  rw [h,(axes hn hε i).2,(axes hn hη i).2,ContinuousLinearMap.neg_apply,axis_apply,
    mark,corner_apply,mul_one,sub_neg_eq_add]

def drop (n : ℕ) (ε η : ℝ) := (η-ε)/width n ε

theorem drop_pos (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) : 0<drop n ε η :=
  div_pos (sub_pos.mpr he) (width_pos hn hε)

def ratio (n : ℕ) (ε η : ℝ) (l : Dual n) := supVal (cut n η) l / supVal (cut n ε) l

theorem trace_pair (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (c : ℝ) :
    (∀ i, ratio n ε η (axis i)-(1-c)=c ∧ ratio n ε η (-axis i)-(1-c)=c) ∧
    ratio n ε η (total n)-(1-c)=c-drop n ε η ∧
    ratio n ε η (-total n)-(1-c)=c-drop n ε η := by
  have he : width n η/width n ε-(1-c)=c-drop n ε η := by
    have h := width_pos hn hε
    unfold drop
    field_simp
    unfold width
    ring
  refine ⟨fun i => ⟨?_,?_⟩,?_,?_⟩
  · rw [ratio,(axes hn hε i).1,(axes hn hη i).1];ring
  · rw [ratio,(axes hn hε i).2,(axes hn hη i).2];ring
  · rw [ratio,(diagonals hn hε).1,(diagonals hn hη).1];exact he
  rw [ratio,(diagonals hn hε).2,(diagonals hn hη).2];exact he

end Planar.BAV