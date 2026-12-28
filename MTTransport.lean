import MTConvert

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {a b p : ℝ}

theorem convert_dir (ha : 0 < a) (p : ℝ) :
    (a ≤ 1 ∧ StrictMonoOn (convertH a p) (Ioi 0)) ∨
    (1 < a ∧ StrictAntiOn (convertH a p) (Ioi 0)) := by
  rcases lt_trichotomy a 1 with e|e|e
  · refine Or.inl ⟨e.le,?_⟩
    intro u hu v _ huv
    simp only [convertH,if_neg e.ne]
    exact sub_lt_sub_right (div_lt_div_of_pos_right (Real.log_lt_log (mul_pos ha hu)
      (mul_lt_mul_of_pos_left huv ha)) (sub_pos.mpr e)) _
  · subst a
    refine Or.inl ⟨le_rfl,?_⟩
    intro u _ v _ huv
    simpa [convertH] using huv
  refine Or.inr ⟨e,?_⟩
  intro u hu v _ huv
  simp only [convertH,if_neg e.ne',div_eq_mul_inv]
  exact sub_lt_sub_right (mul_lt_mul_of_neg_right (Real.log_lt_log (mul_pos ha hu)
    (mul_lt_mul_of_pos_left huv ha)) (inv_lt_zero.mpr (sub_neg.mpr e))) _

theorem convert_inj (ha : 0 < a) (p : ℝ) : InjOn (convertH a p) (Ioi 0) :=
  (convert_dir ha p).elim (fun h => h.2.injOn) (fun h => h.2.injOn)

theorem convert_range (ha : 0 < a) (p : ℝ) (hx : 0 < x) (hy : 0 < y) :
    convertH a p '' uIcc x y = uIcc (convertH a p x) (convertH a p y) := by
  have hc : ContinuousOn (convertH a p) (Ioi 0) := by
    unfold convertH
    by_cases e : a = 1
    · simp only [if_pos e]
      fun_prop
    simp only [if_neg e]
    exact (((continuousOn_const.mul continuousOn_id).log (fun _ ht =>
      (mul_pos ha ht).ne')).div_const _).sub continuousOn_const
  have hi : uIcc x y ⊆ Ioi 0 := fun _ ht => lt_of_lt_of_le (lt_min hx hy) ht.1
  refine Subset.antisymm ?_ (intermediate_value_uIcc (hc.mono hi))
  rintro _ ⟨z,hz,rfl⟩
  have hz' := hi hz
  rcases mem_uIcc.mp hz with e|e <;> rcases convert_dir ha p with ⟨_,h⟩|⟨_,h⟩
  · exact mem_uIcc.mpr (Or.inl ⟨h.monotoneOn hx hz' e.1,h.monotoneOn hz' hy e.2⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨h.antitoneOn hz' hy e.2,h.antitoneOn hx hz' e.1⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨h.monotoneOn hy hz' e.1,h.monotoneOn hz' hx e.2⟩)
  exact mem_uIcc.mpr (Or.inl ⟨h.antitoneOn hz' hx e.2,h.antitoneOn hy hz' e.1⟩)

theorem convert_sign (ha : 0 < a) (p : ℝ) (hx : 0 < x) (hy : 0 < y)
    (he : 0 < (x-y)*(if a = 1 then 1 else 1-a)*b) :
    0 < (convertH a p x - convertH a p y)*b := by
  rw [mul_pos_iff] at he ⊢
  rcases convert_dir ha p with ⟨e,h⟩|⟨e,h⟩
  · have hp : 0 < (if a = 1 then 1 else 1-a) := by
      split_ifs with eq
      · exact one_pos
      exact sub_pos.mpr (lt_of_le_of_ne e eq)
    rcases he with ⟨l,r⟩|⟨l,r⟩
    · exact Or.inl ⟨sub_pos.mpr (h hy hx (sub_pos.mp (pos_of_mul_pos_left l hp.le))),r⟩
    exact Or.inr ⟨sub_neg.mpr (h hx hy (sub_neg.mp (neg_of_mul_neg_left l hp.le))),r⟩
  rw [if_neg e.ne'] at he
  have hn := le_of_lt (sub_neg.mpr e)
  rcases he with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨sub_pos.mpr (h hx hy (sub_neg.mp (neg_of_mul_pos_left l hn))),r⟩
  exact Or.inr ⟨sub_neg.mpr (h hy hx (sub_pos.mp (pos_of_mul_neg_left l hn))),r⟩

end Planar.MT
