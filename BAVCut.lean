import BAVLaw
import HBBox

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

def axis (i : Fin n) : Dual n := EuclideanSpace.proj i
def total (n : ℕ) : Dual n := ∑ i : Fin n, axis i
def corner (n : ℕ) (r : ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ => r)
def width (n : ℕ) (ε : ℝ) := (n:ℝ)-ε
def box (n : ℕ) := HB.rect (n:=n) (fun _ => -1) (fun _ => 1)
def cut (n : ℕ) (ε : ℝ) := box n ∩ {x | |total n x|≤width n ε}
def mark (n : ℕ) (ε : ℝ) := corner n (width n ε/(n:ℝ))

@[simp] theorem axis_apply (x : Space n) (i : Fin n) : axis i x=x i := rfl

theorem total_apply (x : Space n) : total n x=∑ i, x i := by
  rw [total,ContinuousLinearMap.sum_apply]
  simp

@[simp] theorem corner_apply (r : ℝ) (i : Fin n) : corner n r i=r := rfl

@[simp] theorem total_corner (n : ℕ) (r : ℝ) : total n (corner n r)=n*r := by
  simp [total_apply]

theorem width_gt (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) : 1<width n ε := by
  have hh : (2:ℝ)≤n := by exact_mod_cast hn
  unfold width; linarith only [hh,hε.2]

theorem width_pos (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) : 0<width n ε :=
  (zero_lt_one.trans (width_gt hn hε))

theorem cut_compact (n : ℕ) (ε : ℝ) : IsCompact (cut n ε) :=
  (HB.rect_compact _ _).inter_right (isClosed_le (total n).continuous.abs continuous_const)

theorem cut_convex (n : ℕ) (ε : ℝ) : Convex ℝ (cut n ε) := by
  intro x hx y hy a b ha hb h
  have hp {r u t : ℝ} (hu : u∈Icc (-r) r) (ht : t∈Icc (-r) r) :
      a*u+b*t∈Icc (-r) r := convex_Icc _ _ hu ht ha hb h
  refine ⟨fun i => hp (hx.1 i) (hy.1 i),?_⟩
  change |total n (a • x+b • y)| ≤ _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact abs_le.mpr (hp (abs_le.mp hx.2) (abs_le.mp hy.2))

theorem cut_interior (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) : (0:Space n)∈interior (cut n ε) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hi : ∀ᶠ x : Space n in 𝓝 0, ∀ i, axis i x ∈ Ioo (-1:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    exact ((axis i).continuous.tendsto 0).eventually
      (isOpen_Ioo.mem_nhds (by simp))
  have ht := (total n).continuous.abs.tendsto 0
  rw [map_zero,abs_zero] at ht
  filter_upwards [hi,ht.eventually_lt_const (width_pos hn hε)] with x hx ht'
  exact ⟨fun i => Ioo_subset_Icc_self (hx i),ht'.le⟩

theorem cut_solid (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) : PR.Solid (cut n ε) := by
  refine ⟨cut_compact n ε,cut_convex n ε,?_⟩
  have h := isOpen_interior.measure_pos volume ⟨_,cut_interior hn hε⟩
  exact ENNReal.toReal_pos (h.trans_le (measure_mono interior_subset)).ne'
    (cut_compact n ε).measure_lt_top.ne

theorem mark_coord (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) :
    width n ε/(n:ℝ)∈Ioo (0:ℝ) 1 := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact ⟨div_pos (width_pos hn hε) hp,(div_lt_one hp).mpr (sub_lt_self _ hε.1)⟩

theorem mark_total (hn : 1<n) (ε : ℝ) : total n (mark n ε)=width n ε := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [mark,total_corner,mul_div_cancel₀ _ hp.ne']

theorem mark_mem (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) : mark n ε∈cut n ε := by
  have hp := mark_coord hn hε
  refine ⟨fun _ => ⟨(neg_one_lt_zero.trans hp.1).le,hp.2.le⟩,?_⟩
  change |total n (mark n ε)| ≤ _
  rw [mark_total hn,abs_of_pos (width_pos hn hε)]

theorem cut_neg {x : Space n} (hx : x∈cut n ε) : -x∈cut n ε := by
  refine ⟨fun i => ⟨neg_le_neg (hx.1 i).2,neg_le.mp (hx.1 i).1⟩,?_⟩
  change |total n (-x)| ≤ _
  rw [map_neg,abs_neg]
  exact hx.2

theorem cut_support (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1)
    {l : Dual n} {r : ℝ} (h : ∀ x∈cut n ε, |l x|≤r) {z : Space n} (hz : z∈cut n ε)
    (he : l z=r) : supVal (cut n ε) l=r ∧ supVal (cut n ε) (-l)=r := by
  have hk := cut_solid hn hε
  obtain ⟨x,hx,hx',_⟩ := sup_bound hk l
  obtain ⟨y,hy,hy',_⟩ := sup_bound hk (-l)
  refine ⟨le_antisymm (hx'.trans_le ((le_abs_self _).trans (h x hx)))
    (he.symm.trans_le (sup_mem hk hz l)),le_antisymm ?_ ?_⟩
  · rw [hy',ContinuousLinearMap.neg_apply]
    exact (neg_le_abs _).trans (h y hy)
  simpa only [ContinuousLinearMap.neg_apply,map_neg,neg_neg,he] using sup_mem hk (cut_neg hz) (-l)

theorem axes (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (i : Fin n) :
    supVal (cut n ε) (axis i)=1 ∧ supVal (cut n ε) (-axis i)=1 := by
  let z : Space n := EuclideanSpace.single i 1
  have hz : z∈cut n ε := by
    refine ⟨?_,?_⟩
    · intro j
      simp only [z,EuclideanSpace.single_apply]
      split <;> norm_num
    change |total n z| ≤ _
    simpa [z,total_apply,EuclideanSpace.single_apply] using (width_gt hn hε).le
  exact cut_support hn hε (fun x hx => abs_le.mpr (hx.1 i)) hz (by simp [z])

theorem diagonals (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) :
    supVal (cut n ε) (total n)=width n ε ∧ supVal (cut n ε) (-total n)=width n ε :=
  cut_support hn hε (fun _ hx => hx.2) (mark_mem hn hε) (mark_total hn ε)

end Planar.BAV