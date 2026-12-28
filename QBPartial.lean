import QBGroups
import QBPrefix

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k t : ℕ}


theorem Rate.partial_bounds (h : Rate r β) (ht : 0 < t) (ht' : t ≤ r*N) :
    Epartial r β N t ≤ E r β N (groups r t) ∧
    E r β N (groups r t) ≤ Epartial r β N t + r := by
  have hr : 0 < r := lt_trans (by decide) h.r_large
  have hp := groups_pos hr ht
  have hu := groups_le hr ht'
  obtain ⟨ha,hb⟩ := h.count (show groups r t - 1 < N by omega)
  rw [Nat.sub_add_cancel hp] at ha hb
  simp only [Epartial,Nat.sub_add_cancel hp]
  omega

theorem Rate.incomplete (h : Rate r β) (hn : 144 ≤ N) (ht : 0 < t) (ht' : t ≤ r*N) :
    |V ((groups r t:ℝ)/D r β N)+Epartial r β N t-β*t| ≤ (5+r)*Real.sqrt t := by
  have hr : 0 < r := lt_trans (by decide) h.r_large
  obtain ⟨hc,hd⟩ := abs_le.mp (h.prefix hn (groups_pos hr ht) (groups_le hr ht'))
  obtain ⟨ha,hb⟩ := h.partial_bounds ht ht'
  have ha' : (Epartial r β N t:ℝ) ≤ E r β N (groups r t) := by exact_mod_cast ha
  have hb' : (E r β N (groups r t):ℝ) ≤ (Epartial r β N t:ℝ)+r := by exact_mod_cast hb
  have hs : Real.sqrt (groups r t) ≤ Real.sqrt t :=
    Real.sqrt_le_sqrt (by exact_mod_cast groups_le_self hr ht)
  have hg : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  have hg' := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) r)
  obtain ⟨hi,hj⟩ := groups_bounds hr ht
  rw [Nat.mul_sub,Nat.mul_one] at hi
  have hi' : (r:ℝ)*groups r t ≤ (t:ℝ)+r := by
    exact_mod_cast (show r*groups r t ≤ t+r by omega)
  have hj' : (t:ℝ) ≤ (r:ℝ)*groups r t := by exact_mod_cast hj
  have hk := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hj') h.pos.le
  have hl := mul_le_mul_of_nonneg_right h.lt.le (sub_nonneg.mpr hj')
  rw [abs_le]
  constructor <;> linarith only [hc,hd,ha',hb',hs,hg',hi',hk,hl]

end Planar.QB
