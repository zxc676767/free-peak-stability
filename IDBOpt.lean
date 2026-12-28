import IDBStar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}

theorem premium (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hF : Formula n s)
    (hc : c∈Ioo (-1:ℝ) 1) : price n s c < priceStar n s c := by
  have ht := (pure hn hs hF hc zero_le_one _).2.mpr rfl
  obtain ⟨hu,hv⟩ := positive hn hs hc zero_le_one 0 (1*aStar n s c)
  rw [ht,one_mul,one_mul] at hu hv
  exact hu.lt_of_ne fun hh => (a_pos hs hc).ne (by simpa only [one_mul] using (hv.mp hh.symm).1)

theorem obstructed (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hF : Formula n s)
    (hc : c∈Ioo (-1:ℝ) 1) (hr : 0<r) (hb : b<0) (v : ℝ) :
    r * priceStar n s c < cost n s c r b v := by
  let e := r*a n s c
  have he : 0<e := mul_pos hr (a_pos hs hc)
  let t := -b/(e-b)
  have ht : t∈Ioo (0:ℝ) 1 := ⟨div_pos (neg_pos.mpr hb) (by linarith),
    (div_lt_one (by linarith : 0<e-b)).mpr (by linarith)⟩
  have hz : (1-t)*b+t*e=0 := by
    unfold t
    have hp : 0<e-b := by linarith
    field_simp
    ring
  have ha := mix hn hs c r b v e (Ioo_subset_Icc_self ht)
  rw [hz,(positive hn hs hc hr.le e 0).2.mpr ⟨rfl,rfl⟩] at ha
  have hu := (pure hn hs hF hc hr.le _).1.trans ha
  have hl := mul_lt_mul_of_pos_left (premium hn hs hF hc) hr
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ht.2.le : 0≤1-t)
  linarith only [hu,mul_lt_mul_of_pos_left hl ht.1]

theorem negative (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hF : Formula n s)
    (hc : c∈Ioo (-1:ℝ) 1) (hr : r<0) (hb : 0≤b) (v : ℝ) :
    (-r)*priceStar n s (-c) ≤ cost n s c r b v ∧
      (cost n s c r b v = (-r)*priceStar n s (-c) ↔ b=0 ∧ v=r*aStar n s (-c)) := by
  rw [←reflected]
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [neg_zero]
    simpa only [neg_mul,neg_inj,true_and] using pure hn hs hF (YJ.flip hc) (neg_nonneg.mpr hr.le) (-v)
  · have hl := obstructed hn hs hF (YJ.flip hc) (neg_pos.mpr hr) (neg_neg_of_pos h) (-v)
    exact ⟨hl.le,⟨fun he => (hl.ne' he).elim,fun he => (h.ne' he.1).elim⟩⟩

end Planar.IDB
