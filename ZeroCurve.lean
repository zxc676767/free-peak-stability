import Tangents

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare
variable {D : ℝ → ℝ} {p b t q : ℝ}

/-- To the right of the knot, a supergradient of the model is strictly
above its initial segment. Only the tangent inequality at the knot is needed. -/
theorem model_strict (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ J) (ht : b < t) {d : ℝ}
    (hs : ∀ s ∈ Icc (0:ℝ) 1, Dplus p b s ≤ Dplus p b t + d*(s-t)) :
    Dplus p b (b/2) < Dplus p b t + d*(b/2-t) := by
  let k := (1-p)/(1-b)
  have hk : 0 < k := div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hb.2)
  have eq : Dplus p b t = 1-p*t-k*(t-b) := by
    rw [Dplus,max_eq_left (sub_nonneg.mpr ht.le)]
  have e := hs b ⟨hb.1.le,hb.2.le⟩
  rw [Dplus_left p le_rfl,eq] at e
  have hd : d ≤ -p-k := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
    linarith only [e]
  have hpos := hb.1
  rw [Dplus_left p (show b/2 ≤ b by linarith),eq]
  linarith only [e,mul_le_mul_of_nonneg_right hd hpos.le,mul_pos hk hpos]

theorem neg_curve (hd : Radius D) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ J) (hq : 0 < q) :
    Curve q b (fun t => -mix D (Dplus p b) t) := by
  let E := Dplus p b
  have he : Radius E := Dplus_radius hp hb
  let w := fun s => -mix D E s
  have hn : Nice w := by
    simpa only [zero_sub] using (nice_const 0).sub (nice_mix hd he)
  have hw : Kernel q w := ⟨fun _ h => (mix_cont hd he h).neg, wt_int hq hn⟩
  refine ⟨hw, ?_⟩
  intro t ht
  obtain ⟨a,ha,hA⟩ := up_slope hd ht
  obtain ⟨c,hc,hC⟩ := up_slope he ht
  let d := -((a+c)/2)
  have hdw : HasDerivWithinAt w d (Ioi t) t := by
    apply (((ha.add hc).div_const 2).neg).congr_of_eventuallyEq (f₁ := w) _
      (congrArg Neg.neg (mix_eq D E ht))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs
    exact congrArg Neg.neg (mix_eq D E hs)
  have l (s) (hs : s ∈ Ioo (0:ℝ) t) : w t+d*(s-t) ≤ w s := by
    have h : s ∈ J := ⟨hs.1,hs.2.trans ht.2⟩
    have h' : s ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2.le⟩
    unfold w d
    rw [mix_eq _ _ h,mix_eq _ _ ht]
    linarith only [hA s h',hC s h']
  have hc' := tangent_avg hq ht hw l
  refine ⟨d,hdw,hc'.1,fun hbt => hc'.2 ?_⟩
  have h : b/2 ∈ Ioo (0:ℝ) t := ⟨half_pos hb.1,(half_lt_self hb.1).trans hbt⟩
  have h' : b/2 ∈ J := ⟨h.1,h.2.trans ht.2⟩
  refine ⟨b/2,h,?_⟩
  unfold w d
  rw [mix_eq _ _ h',mix_eq _ _ ht]
  have hE : E (b/2) < E t + c*(b/2-t) := model_strict hp hb hbt hC
  linarith only [hE,hA (b/2) ⟨h'.1.le,h'.2.le⟩]

end Planar.Compare
