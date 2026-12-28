import BAVSimplex

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

theorem simplex_volume (n : ℕ) : volume.real (simplex n 1) = 1/(n.factorial:ℝ) := by
  induction n with
  | zero =>
      have he : simplex 0 1=HB.rect (n:=0) (fun _ => 0) (fun _ => 1) := by
        ext x
        exact ⟨fun _ i => Fin.elim0 i,fun _ => ⟨fun i => Fin.elim0 i,by simp [total_apply]⟩⟩
      rw [he,HB.rect_vol (fun _ => zero_le_one)]
      simp
  | succ n ih =>
      rw [simplex_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        div_mul_div_comm,one_mul]

def cap (n : ℕ) (ε : ℝ) := box n ∩ {x | total n x < -width n ε}

theorem cap_eq (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    cap n ε = (fun x => corner n (-1)+x) '' simplex n ε := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    refine ⟨x-corner n (-1),⟨fun i => sub_nonneg.mpr (hx i).1,?_⟩,add_sub_cancel _ _⟩
    change total n x < -width n ε at hx'
    rw [map_sub,total_corner]
    unfold width at hx'
    linarith only [hx']
  rintro ⟨x,hx,rfl⟩
  constructor
  · intro i
    change -1+x i ∈ Icc (-1:ℝ) 1
    exact ⟨le_add_of_nonneg_right (hx.1 i),by linarith only [coord_lt hx i,hε.2]⟩
  change total n (corner n (-1)+x)< -width n ε
  rw [map_add,total_corner,width]
  linarith only [hx.2]

theorem cap_volume (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    volume.real (cap n ε) = ε^n/(n.factorial:ℝ) := by
  rw [cap_eq n hε,PR.vol_translate,simplex_scale n hε.1,NI.smul_volume _ hε.1.le,
    simplex_volume,←mul_div_assoc,mul_one]

theorem box_neg {x : Space n} (hx : x∈box n) : -x∈box n :=
  fun i => ⟨neg_le_neg (hx i).2,neg_le.mp (hx i).1⟩

theorem removed (n : ℕ) (ε : ℝ) :
    box n \ cut n ε= -(cap n ε) ∪ cap n ε := by
  ext x
  have he : x ∈ -(cap n ε) ↔ -x ∈ cap n ε := Iff.rfl
  rw [mem_union,he]
  constructor
  · rintro ⟨hx,hx'⟩
    by_cases h : total n x< -width n ε
    · exact Or.inr ⟨hx,h⟩
    refine Or.inl ⟨box_neg hx,?_⟩
    change total n (-x)< -width n ε
    rw [map_neg,neg_lt_neg_iff]
    exact lt_of_not_ge fun hh => hx' ⟨hx,abs_le.mpr ⟨le_of_not_gt h,hh⟩⟩
  rintro (⟨hx,hx'⟩|⟨hx,hx'⟩)
  · refine ⟨by simpa using box_neg hx,fun h => ?_⟩
    change total n (-x)< -width n ε at hx'
    rw [map_neg,neg_lt_neg_iff] at hx'
    exact (not_le.mpr hx') (abs_le.mp h.2).2
  exact ⟨hx,fun h => (not_le.mpr (show total n x< -width n ε from hx')) (abs_le.mp h.2).1⟩

theorem cut_volume (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) :
    volume.real (cut n ε) = 2^n-2*ε^n/(n.factorial:ℝ) := by
  have hb : IsCompact (box n) := HB.rect_compact _ _
  have h₀ : volume.real (box n)=2^n := by
    rw [box,HB.rect_vol (fun _ => (show (-1:ℝ)≤1 by norm_num))]
    simp [show (1:ℝ)-(-1)=2 by norm_num]
  have hm : MeasurableSet (cap n ε) :=
    hb.measurableSet.inter (isOpen_lt (total n).continuous continuous_const).measurableSet
  have hd : Disjoint (-(cap n ε)) (cap n ε) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have ha : total n (-x)< -width n ε := (show -x∈cap n ε from hx).2
    have hb' : total n x< -width n ε := hx'.2
    rw [map_neg] at ha
    linarith only [ha,hb',width_pos hn hε]
  have h₁ : -(cap n ε)⊆box n := fun x hx => by
    simpa using box_neg (show -x∈cap n ε from hx).1
  have h₂ : cap n ε⊆box n := inter_subset_left
  have h := measureReal_diff (show cut n ε⊆box n from inter_subset_left)
    (cut_compact _ _).measurableSet hb.measure_lt_top.ne (μ:=volume)
  rw [removed,measureReal_union hd hm (measure_ne_top_of_subset h₁ hb.measure_lt_top.ne)
    (measure_ne_top_of_subset h₂ hb.measure_lt_top.ne),h₀] at h
  have hneg : volume.real (-(cap n ε))=volume.real (cap n ε) := by
    simp [Measure.real]
  rw [hneg,cap_volume n hε] at h
  rw [mul_div_assoc (2:ℝ)]
  linarith only [h]

end Planar.BAV