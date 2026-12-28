import LogConcavity

/-! Two-crossing comparison on the positive-power side. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Pos
def cut (T : ℝ) (f : ℝ → ℝ) := (Ioo 0 T).indicator f
def cone (A T t : ℝ) := A*(1-t/T)
def gap (D : ℝ → ℝ) (n : ℕ) (A T t : ℝ) :=
  cut 1 (fun u => D u ^ n) t - cut T (fun u => cone A T u ^ n) t

variable {D : ℝ → ℝ} {n : ℕ} {A T h : ℝ}

theorem pos_range (hd : Radius D) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < D t := by
  have hc := hd.concave.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,hd.initial] at hc
  linarith only [ht.2,hc,mul_nonneg ht.1.le hd.terminal]

theorem signs (hd : Radius D) (ha : 0 < A) (ht : 0 < T) (n : ℕ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 < b ∧
      ∀ t : ℝ, 0 < t →
      (a < t → t < b → 0 ≤ gap D n A T t) ∧
      (0 < gap D n A T t → a ≤ t ∧ t ≤ b) := by
  let S := {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < (D - cone A T) t}
  have hv : Convex ℝ S := by
    have hl : ConvexOn ℝ (Ioo (0:ℝ) 1) (cone A T) := by
      refine ⟨convex_Ioo _ _,?_⟩
      intro x _ y _ a b _ _ hab
      simp only [smul_eq_mul,cone,div_eq_mul_inv]
      apply le_of_eq
      linear_combination -A*hab
    exact ((hd.concave.subset Ioo_subset_Icc_self (convex_Ioo _ _)).sub hl).convex_gt 0
  have sign (t : ℝ) (hp : 0 < t) :
      (t ∈ S → 0 ≤ gap D n A T t) ∧ (0 < gap D n A T t → t ∈ S) := by
    have hc (h : t < T) : 0 ≤ cone A T t :=
      mul_nonneg ha.le (sub_nonneg.mpr ((div_le_one ht).mpr h.le))
    by_cases h : t < 1
    · have hi : t ∈ Ioo (0:ℝ) 1 := ⟨hp,h⟩
      rw [gap,cut,indicator_of_mem hi,cut]
      by_cases hu : t < T
      · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) T from ⟨hp,hu⟩)]
        constructor
        · intro hx
          exact sub_nonneg.mpr (pow_le_pow_left₀ (hc hu) (sub_pos.mp hx.2).le _)
        · intro hx
          refine ⟨hi,sub_pos.mpr (lt_of_not_ge (fun he => ?_))⟩
          exact (sub_pos.mp hx).not_le (pow_le_pow_left₀ (pos_range hd hi).le he _)
      · rw [indicator_of_not_mem (show t ∉ Ioo (0:ℝ) T from fun h => hu h.2), sub_zero]
        refine ⟨fun _ => pow_nonneg (pos_range hd hi).le _,fun _ => ⟨hi,sub_pos.mpr ?_⟩⟩
        exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha.le
          (sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_gt hu)))) (pos_range hd hi)
    · have hnot : t ∉ Ioo (0:ℝ) 1 := fun e => h e.2
      rw [gap,cut,indicator_of_not_mem hnot]
      refine ⟨fun he => (hnot he.1).elim,fun he => ?_⟩
      apply False.elim
      apply (sub_pos.mp he).not_le
      unfold cut
      by_cases hu : t ∈ Ioo (0:ℝ) T
      · rw [indicator_of_mem hu]; exact pow_nonneg (hc hu.2) _
      · rw [indicator_of_not_mem hu]
  by_cases hn : S.Nonempty
  · have hl : BddBelow S := ⟨0,fun _ hx => hx.1.1.le⟩
    have hu : BddAbove S := ⟨1,fun _ hx => hx.1.2.le⟩
    obtain ⟨u,hu'⟩ := hn
    refine ⟨sInf S,sSup S,le_csInf ⟨u,hu'⟩ (fun _ hx => hx.1.1.le),
      (csInf_le hl hu').trans (le_csSup hu hu'),hu'.1.1.trans_le (le_csSup hu hu'),?_⟩
    intro t hp
    refine ⟨fun ha hb => (sign t hp).1 ?_,fun he =>
      ⟨csInf_le hl ((sign t hp).2 he),le_csSup hu ((sign t hp).2 he)⟩⟩
    obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨u,hu'⟩) ha
    obtain ⟨y,hy,hty⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨u,hu'⟩) hb
    exact hv.ordConnected.out hx hy ⟨hxt.le,hty.le⟩
  · exact ⟨1,1,zero_le_one,le_rfl,zero_lt_one,fun t hp =>
      ⟨fun h1 h2 => (h1.not_le h2.le).elim,fun he => (hn ⟨t,(sign t hp).2 he⟩).elim⟩⟩

theorem test_sign (hd : Radius D) (ha : 0 < A) (ht : 0 < T) (n : ℕ) (hh : 0 < h) :
    ∃ u v : ℝ, 0 < u+v ∧ ∀ t : ℝ,
      (t^h-u)*(t^h-v)*gap D n A T t ≤ 0 := by
  obtain ⟨a,b,ha',hab,hb,hs⟩ := signs hd ha ht n
  refine ⟨a^h,b^h,add_pos_of_nonneg_of_pos (Real.rpow_nonneg ha' _)
    (Real.rpow_pos_of_pos hb _),?_⟩
  intro t
  by_cases hp : 0 < t
  · rcases lt_or_ge 0 (gap D n A T t) with hg|hg
    · obtain ⟨hu,hv⟩ := (hs t hp).2 hg
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Real.rpow_le_rpow ha' hu hh.le))
        (sub_nonpos.mpr (Real.rpow_le_rpow hp.le hv hh.le))) hg.le
    rcases lt_or_ge a t with hl|hl
    · rcases lt_or_ge t b with hr|hr
      · rw [le_antisymm hg ((hs t hp).1 hl hr),mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow ha' hl.le hh.le))
        (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hr hh.le))) hg
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow hp.le hl hh.le))
      (sub_nonpos.mpr (Real.rpow_le_rpow hp.le (hl.trans hab) hh.le))) hg
  · simp [gap,cut,indicator,hp]

end Planar.Pos
