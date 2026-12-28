import BBULens
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

open BBG

def surplus (n : ℕ) (ε u v ρ : ℝ) :=
  capPrice n ε u ρ + (ρ^n-(min v ρ)^n)/(n.factorial:ℝ)

def base (n : ℕ) (ε u v : ℝ) :=
  (u^n + v^n - (u-ε)*u^(n-1))/(n.factorial:ℝ)

theorem cap_meas (n : ℕ) (ρ : ℝ) : MeasurableSet (cap n ρ) :=
  (show IsCompact (box n) from HB.rect_compact _ _).measurableSet.inter
    (isOpen_lt (total n).continuous continuous_const).measurableSet

theorem gain (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hu' : u<1)
    (hv : ε<v) (hv' : v<1) (he : ε<ρ) (he' : ρ<1)
    (hpr : volume.real (capPyrOpen n ε u ρ)=capPrice n ε u ρ) :
    volume.real (tent n ε u v \ cut n ρ) = surplus n ε u v ρ := by
  have hv₀ : v∈Ioo (0:ℝ) 1 := ⟨hε.trans hv,hv'⟩
  have hρ : ρ∈Ioo (0:ℝ) 1 := ⟨hε.trans he,he'⟩
  let W := tent n ε u v
  have hb : W ⊆ box n := fun _ h => h.1
  have heq : W \ cut n ρ = W ∩ -(cap n ρ) ∪ W ∩ cap n ρ := by
    rw [← inter_union_distrib_left,←removed]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1,hb h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hd : Disjoint (W ∩ -(cap n ρ)) (W ∩ cap n ρ) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h₁ : total n (-x)< -width n ρ := (show -x∈cap n ρ from hx.2).2
    have h₂ : total n x< -width n ρ := hx'.2.2
    rw [map_neg] at h₁
    linarith only [h₁,h₂,width_pos hn hρ]
  have hfin : volume W ≠ ⊤ := (tent_compact _ _ _ _).measure_lt_top.ne
  have hm : cap n (min v ρ) ⊆ cap n ρ := fun x hx =>
    ⟨hx.1,lt_of_lt_of_le (show total n x < -width n (min v ρ) from hx.2)
      (neg_le_neg (sub_le_sub_left (min_le_right _ _) _))⟩
  have hb' : volume (cap n ρ) ≠ ⊤ :=
    measure_ne_top_of_subset (show cap n ρ ⊆ box n from inter_subset_left)
      (show IsCompact (box n) from HB.rect_compact _ _).measure_lt_top.ne
  change volume.real (W \ _) = _
  rw [heq,measureReal_union hd ((tent_compact _ _ _ _).measurableSet.inter (cap_meas _ _))
    (measure_ne_top_of_subset inter_subset_left hfin)
    (measure_ne_top_of_subset inter_subset_left hfin)]
  unfold W
  have hneg (A : Set (Space n)) : volume.real (-A)=volume.real A := by simp [Measure.real]
  rw [high_cap hn hv₀ hρ,hneg,PR.vol_translate,hpr,low_cap hn hε hu hu' hρ,
    measureReal_diff hm (cap_meas _ _) hb',cap_volume n hρ,
    cap_volume n (show min v ρ∈Ioo (0:ℝ) 1 from
      ⟨lt_min hv₀.1 hρ.1,(min_le_left v ρ).trans_lt hv'⟩),surplus,sub_div]

end Planar.BBU
