import KNLevel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

def budget (C : ℝ) := areaC + 2*C/(floorM*Real.exp (-4))

theorem budget_pos (hC : 0<C) : 0<budget C := by
  have hp := floor_pos
  have ha := area_pos
  unfold budget
  positivity

theorem good (hc : 0≤c) (hc' : c≤1) (hm : floorM ≤ M (lawFn c))
    (hg : Law 0 g) (he : tv (lawFn c) g ≤ C*c) (ht : 1≤t) (ht' : t≤3) :
    ∃ y∈Ioo t (t+1), M (lawFn c)*Real.exp (-y) ≠ M g ∧
      delta (JW.slice 0 y) (HI.slice g (M (lawFn c)) y) ≤ budget C*c := by
  obtain ⟨hf,_,hl⟩ := JW.normalized (s:=0) (by norm_num) hc
  obtain ⟨y,hy,hr,h⟩ := HI.good hf.M_eq.1 hf hg t
  have hy' := zero_lt_one.trans (ht.trans_lt hy.1)
  have hl' : HI.slice (lawFn c) (M (lawFn c)) y = JW.slice c y := by
    change level (lawFn c) y = _
    simpa only [Ref.T,if_true] using hl y hy'
  rw [hl'] at h
  have hm' := mul_le_mul hm
    (Real.exp_le_exp.mpr (show (-4:ℝ) ≤ -(t+1) by linarith)) (Real.exp_pos _).le hf.M_eq.1.le
  have hb := (mul_le_mul_of_nonneg_left hm' (delta_nn (JW.slice c y)
    (HI.slice g (M (lawFn c)) y))).trans (h.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hp := mul_pos floor_pos (Real.exp_pos (-4))
  refine ⟨y,hy,hr,(delta_triangle (body_compact _ _) (body_compact c y)
    (show IsCompact (HI.slice g (M (lawFn c)) y) from
      hg.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _)))).trans ?_⟩
  rw [budget,add_mul,div_mul_eq_mul_div,mul_assoc (2:ℝ)]
  exact add_le_add (slice_diff hc hc' hy' (by linarith only [hy.2,ht'])) ((le_div_iff₀ hp).mpr hb)

structure Two (C c : ℝ) (g : JW.E → ℝ) (K : Set JW.E) (z : JW.E) (u v : ℝ) : Prop where
  lo : u∈Ioo (1:ℝ) 2
  hi : v∈Ioo (3:ℝ) 4
  pos : 0<shift c g + u
  first : delta (JW.slice 0 u) (shell K z (shift c g + u)) ≤ budget C*c
  second : delta (JW.slice 0 v) (shell K z (shift c g + v)) ≤ budget C*c

theorem two_levels (hc : 0≤c) (hc' : c≤1) (hm : floorM ≤ M (lawFn c))
    (hs : budget C*c ≤ V₀/32) (hg : Law 0 g) (he : tv (lawFn c) g ≤ C*c)
    (hK : PR.Solid K) (h₀ : 0∈K) (hG : g = TD.gauge 0 (M g) K z) :
    ∃ u v, Two C c g K z u v := by
  obtain ⟨hf,_,_⟩ := JW.normalized (s:=0) (by norm_num) hc
  obtain ⟨u,hu,hr,hU⟩ := good hc hc' hm hg he le_rfl (by norm_num)
  obtain ⟨v,hv,_,hV⟩ := good hc hc' hm hg he (by norm_num) (le_refl 3)
  norm_num at hu hv
  have hmf := hf.M_eq.1
  have hmg := hg.M_eq.1
  have hshift (t : ℝ) : M (lawFn c) * Real.exp (-t) = M g * Real.exp (-(shift c g+t)) := by
    rw [neg_add,Real.exp_add,← mul_assoc]
    have hx : M g * Real.exp (-shift c g) = M (lawFn c) := by
      rw [show -shift c g = Real.log (M (lawFn c)) - Real.log (M g) by unfold shift;ring,
        Real.exp_sub,Real.exp_log hmf,Real.exp_log hmg,mul_div_cancel₀ _ hmg.ne']
    rw [hx]
  have hτ : 0 < shift c g + u := by
    rcases lt_or_gt_of_ne hr with hh|hh
    · rw [hshift u] at hh
      have ht : Real.exp (-(shift c g+u)) < 1 := (mul_lt_mul_left hmg).mp (by simpa using hh)
      linarith only [Real.exp_lt_one_iff.mp ht]
    have he' : HI.slice g (M (lawFn c)) u = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      exact fun x hx => (not_le.mpr hh)
        ((show M (lawFn c)*Real.exp (-u) ≤ g x from hx).trans (hg.M_eq.2 x))
    rw [he',delta_empty,body_vol (zero_lt_one.trans hu.1)] at hU
    have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ hu.1.le (n:=3)) Vpos.le
    linarith only [hU,hs,Vpos,ht]
  have hlevel (t : ℝ) (ht : 0<shift c g+t) :
      HI.slice g (M (lawFn c)) t = shell K z (shift c g+t) := by
    ext x
    rw [HI.slice,mem_setOf_eq,hshift t]
    have hw := (congrArg (fun F => M g * Real.exp (-(shift c g+t)) ≤ F x) hG).to_iff.trans
      (TD.level_gauge hmg hK h₀ ht)
    simpa only [Ref.T,if_true] using hw
  rw [hlevel u hτ] at hU
  rw [hlevel v (by linarith only [hτ,hu.2,hv.1])] at hV
  exact ⟨u,v,hu,hv,hτ,hU,hV⟩

end Planar.KN
