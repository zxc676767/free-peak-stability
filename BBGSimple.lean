import BBGBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBG
open Dimension ND NP NJ BAV
variable {n : ℕ} {ε u v t r : ℝ}


theorem simplex_measure (n : ℕ) (hr : 0<r) :
    volume.real (simplex n r) = r^n/(n.factorial:ℝ) := by
  rw [simplex_scale n hr, NI.smul_volume _ hr.le,simplex_volume,←mul_div_assoc,mul_one]

theorem simplex_finite (n : ℕ) (r : ℝ) : volume (simplex n r) ≠ ⊤ := by
  have hh : simplex n r ⊆ HB.rect (n:=n) (fun _ => 0) (fun _ => r) :=
    fun _ hx i => ⟨hx.1 i,(coord_lt hx i).le⟩
  exact measure_ne_top_of_subset hh (HB.rect_compact _ _).measure_lt_top.ne

theorem capPyrOpen_subset (n : ℕ) (ε u v : ℝ) : capPyrOpen n ε u v ⊆ simplex n v :=
  fun _ h => ⟨h.1,h.2.2.1⟩

theorem divide_open (n : ℕ) (hε : 0<ε) (hu : ε<u) (hv : u≤v) :
    capPyrOpen n ε u v = capPyrOpen n ε u u ∪ (simplex n v \ simplex n u) := by
  ext y
  constructor
  · intro h
    by_cases hh : total n y<u
    · exact Or.inl ⟨h.1,h.2.1,hh,h.2.2.2⟩
    exact Or.inr ⟨⟨h.1,h.2.2.1⟩,fun hy => hh hy.2⟩
  rintro (h|⟨h,hy⟩)
  · exact ⟨h.1,h.2.1,h.2.2.1.trans_le hv,h.2.2.2⟩
  have hh : u ≤ total n y := le_of_not_gt fun hn => hy ⟨h.1,hn⟩
  refine ⟨h.1,hu.le.trans hh,h.2,fun i => ?_⟩
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh))
    (mul_nonneg (sub_nonneg.mpr hu.le) (h.1 i))

theorem split_volume (n : ℕ) (hε : 0<ε) (hu : ε<u) (hv : u≤v) :
    volume.real (capPyrOpen n ε u v) = volume.real (capPyrOpen n ε u u) +
      (v^n-u^n)/(n.factorial:ℝ) := by
  have h : simplex n u ⊆ simplex n v := fun _ hy => ⟨hy.1,hy.2.trans_le hv⟩
  have hd : Disjoint (capPyrOpen n ε u u) (simplex n v \ simplex n u) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 (capPyrOpen_subset _ _ _ _ hx))
  have hf := simplex_finite n v
  have hf' : volume (capPyrOpen n ε u u) ≠ ⊤ :=
    measure_ne_top_of_subset (capPyrOpen_subset _ _ _ _ ) (simplex_finite _ _)
  have hf'' : volume (simplex n v \ simplex n u) ≠ ⊤ :=
    measure_ne_top_of_subset diff_subset hf
  rw [divide_open n hε hu hv,measureReal_union hd ((simplex_meas _ _).diff (simplex_meas _ _))
    hf' hf'',measureReal_diff h (simplex_meas _ _) hf,simplex_measure _ ((hε.trans hu).trans_le hv),
    simplex_measure _ (hε.trans hu),sub_div]

end Planar.BBG