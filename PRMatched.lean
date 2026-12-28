import PRPeak
import PRSection

/-! A section at an inner cut has volume equal to the smaller of the
two maximal sectional volumes on either side. This turns rigidity for
maxima into a pointwise identity at every pair of matched cuts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

theorem Body.height_min (h : Body K) (hn : 0 < n) (hx : x ∈ Ioo (left K) (right K)) :
    height K x = min (peak (below K x)) (peak (above K x)) := by
  have hb : height (below K x) x = height K x := by
    have e : slice (below K x) x = slice K x := by ext; simp [below,slice]
    rw [height,height,e]
  have ha : height (above K x) x = height K x := by
    have e : slice (above K x) x = slice K x := by ext; simp [above,slice]
    rw [height,height,e]
  refine le_antisymm (le_min
    (hb.symm.trans_le (height_le_peak (below_compact h.compact x) x))
    (ha.symm.trans_le (height_le_peak (above_compact h.compact x) x))) ?_
  apply le_of_not_gt
  intro hl
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hl
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup
    (range_nonempty (height (below K x))) hl
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := exists_lt_of_lt_csSup
    (range_nonempty (height (above K x))) hr
  have hp := h.height_pos hx
  have hu' : u ≤ x := by
    apply le_of_not_gt
    intro he
    have hu' := not_le.mpr he
    have e : slice (below K x) u = ∅ := by ext; simp [slice,below,hu']
    simp only [height,e,measureReal_empty] at hu
    exact (not_lt.mpr hp.le) hu
  have hv' : x ≤ v := by
    apply le_of_not_gt
    intro he
    have hv' := not_le.mpr he
    have e : slice (above K x) v = ∅ := by ext; simp [slice,above,hv']
    simp only [height,e,measureReal_empty] at hv
    exact (not_lt.mpr hp.le) hv
  have hk := super_convex hn (all_dimensions hn) h.compact h.convex zero_lt_one hp
  rw [one_pow] at hk
  have f₁ : slice (below K x) u = slice K u := by ext; simp [slice,below,hu']
  have f₂ : slice (above K x) v = slice K v := by ext; simp [slice,above,hv']
  have e₁ : u ∈ super K 1 (height K x) := by
    simp only [height,f₁] at hu
    change height K x < height K u/1
    rw [div_one]
    exact hu
  have e₂ : v ∈ super K 1 (height K x) := by
    simp only [height,f₂] at hv
    change height K x < height K v/1
    rw [div_one]
    exact hv
  have hc : height K x < height K x/1 := hk.ordConnected.out e₁ e₂ ⟨hu',hv'⟩
  exact lt_irrefl _ (hc.trans_eq (div_one _))

theorem matched (hk : Body K) (hl : Body L) (hs : IsCompact S)
    (vs : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hm : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ S)
    (hv : volume.real K = volume.real L) (hw : volume.real S ≤ volume.real K)
    (hx : x ∈ Ioo (left K) (right K)) (hy : y ∈ Ioo (left L) (right L))
    (hc : 0 < c) (hc' : c < volume.real K)
    (ek : volume.real (below K x) = c) (el : volume.real (below L y) = c) :
    height K x = height L y := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    rw [hk.height0 hx,hl.height0 hy]
  rw [hk.height_min hn hx,hl.height_min hn hy]
  have ex := area_cut hk.compact x
  have ey := area_cut hl.compact y
  have ez := area_cut hs (a*x+b*y)
  have hm₁ : ∀ u ∈ below K x, ∀ v ∈ below L y, a • u+b • v ∈ below S (a*x+b*y) := by
    intro u hu v hv
    exact ⟨hm u hu.1 v hv.1,add_le_add (mul_le_mul_of_nonneg_left hu.2 ha.le)
      (mul_le_mul_of_nonneg_left hv.2 hb.le)⟩
  have hm₂ : ∀ u ∈ above K x, ∀ v ∈ above L y, a • u+b • v ∈ above S (a*x+b*y) := by
    intro u hu v hv
    exact ⟨hm u hu.1 v hv.1,add_le_add (mul_le_mul_of_nonneg_left hu.2 ha.le)
      (mul_le_mul_of_nonneg_left hv.2 hb.le)⟩
  have h₁ := equal_volume hn (below_compact hk.compact x) (below_compact hl.compact y)
    (below_compact hs _) (below_convex hk.convex x) (below_convex hl.convex y)
    (below_convex vs _) (hc.trans_eq ek.symm) ha hb he hm₁ (ek.trans el.symm)
  have h₂ := equal_volume hn (above_compact hk.compact x) (above_compact hl.compact y)
    (above_compact hs _) (above_convex hk.convex x) (above_convex hl.convex y)
    (above_convex vs _) (by linarith only [hc',ex,ek]) ha hb he hm₂
    (by linarith only [ex,ey,ek,el,hv])
  rw [h₁.2 (by linarith only [ex,ez,hw,h₂.1]),h₂.2 (by linarith only [ex,ez,hw,h₁.1])]

end Planar.PR