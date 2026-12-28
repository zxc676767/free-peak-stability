import MTCommon

/-! For the linear case compactify the knot as p=a/(1+a), with normalized generator min(t,a)/p. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

def squash (t : ℝ) := t/(1+t)
def unsquash (x : ℝ) := x/(1-x)
def lastPoint (I : Set ℝ) := sSup (squash '' I)
def project (p t : ℝ) := t / max p ((1-p)*t)

theorem squash_pos (hx : 0 < x) : 0 < squash x := div_pos hx (by linarith)

theorem squash_lt (hx : 0 < x) : squash x < 1 :=
  (div_lt_one (by linarith : 0 < 1+x)).mpr (by linarith)

theorem squash_strict (hx : 0 < x) (hxy : x < y) : squash x < squash y := by
  rw [squash,squash,div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem squash_unsquash (hx : x < 1) : squash (unsquash x) = x := by
  have h : 0 < 1-x := by linarith
  rw [squash,unsquash,show 1+x/(1-x) = 1/(1-x) by field_simp]
  field_simp

theorem unsquash_squash (hx : 0 < x) : unsquash (squash x) = x := by
  have h : 0 < 1+x := by linarith
  rw [unsquash,squash,show 1-x/(1+x) = 1/(1+x) by field_simp]
  field_simp

theorem last_le_one (hd : Dom I) : lastPoint I ≤ 1 := by
  refine csSup_le (hd.nonempty.image squash) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (squash_lt (hd.pos _ ht)).le

theorem squash_mem (hd : Dom I) (hx : x ∈ I) : squash x ∈ Ioo 0 (lastPoint I) := by
  obtain ⟨y,hy,hxy⟩ := hd.lt hx
  refine ⟨squash_pos (hd.pos _ hx),(squash_strict (hd.pos _ hx) hxy).trans_le
    (le_csSup ?_ (mem_image_of_mem _ hy))⟩
  refine ⟨1,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (squash_lt (hd.pos _ ht)).le

theorem last_pos (hd : Dom I) : 0 < lastPoint I := by
  obtain ⟨x,hx⟩ := hd.nonempty
  exact (squash_mem hd hx).1.trans (squash_mem hd hx).2

theorem unsquash_mem (hd : Dom I) (hx : x ∈ Ioo 0 (lastPoint I)) : unsquash x ∈ I := by
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := exists_lt_of_lt_csSup (hd.nonempty.image squash) hx.2
  have h₁ := sub_pos.mpr (hx.2.trans_le (last_le_one hd))
  have h₂ := hd.pos _ ht
  refine hd.lower ht (div_pos hx.1 h₁) ?_
  rw [unsquash,div_le_iff₀ h₁]
  rw [squash,lt_div_iff₀ (by linarith : 0 < 1+t)] at he
  nlinarith

theorem project_pos (hp : 0 ≤ x) (ht : 0 < y) : 0 < max x ((1-x)*y) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,sub_zero,one_mul]
    exact ht.trans_le (le_max_right _ _)
  exact h.trans_le (le_max_left _ _)

theorem project_bound (p : ℝ) (hp : 0 ≤ p) (ht : 0 < y) : project p y ≤ 1+y := by
  rw [project,div_le_iff₀ (project_pos hp ht)]
  linarith only [le_max_right p ((1-p)*y),
    mul_le_mul_of_nonneg_right (le_max_left p ((1-p)*y)) ht.le]

theorem project_zero (hx : 0 < x) : project 0 x = 1 := by
  rw [project,sub_zero,one_mul,max_eq_right hx.le,div_self hx.ne']

theorem project_last (hd : Dom I) (hx : x ∈ I) : project (lastPoint I) x = x / lastPoint I := by
  have hx' := hd.pos _ hx
  have he := (squash_mem hd hx).2
  rw [squash,div_lt_iff₀ (by linarith : 0 < 1+x)] at he
  rw [project,max_eq_left (by linarith)]

theorem project_mid (hd : Dom I) (hx : x ∈ Ioo 0 (lastPoint I)) (hy : 0 < y) :
    project x y = min y (unsquash x) / x := by
  have hp := hx.1
  have hq := sub_pos.mpr (hx.2.trans_le (last_le_one hd))
  rw [project,unsquash]
  rcases le_total ((1-x)*y) x with h|h
  · rw [max_eq_left h,min_eq_left ((le_div_iff₀ hq).mpr (by rw [mul_comm];exact h))]
  rw [max_eq_right h,min_eq_right ((div_le_iff₀ hq).mpr (by rw [mul_comm];exact h))]
  field_simp
  ring

theorem project_adm (hd : Dom I) (hx : x ∈ Icc 0 (lastPoint I)) :
    Adm I (project x) := by
  have he (t : ℝ) (ht : t ∈ I) : 0 < max x ((1-x)*t) := project_pos hx.1 (hd.pos _ ht)
  have hq := sub_nonneg.mpr (hx.2.trans (last_le_one hd))
  refine ⟨fun t ht => (div_pos (hd.pos _ ht) (he _ ht)).le,?_,hd.convex,?_⟩
  · intro u hu v hv h
    rw [project,project,div_le_div_iff₀ (he _ hu) (he _ hv)]
    rcases le_total ((1-x)*v) x with h'|h'
    · rw [max_eq_left h',max_eq_left ((mul_le_mul_of_nonneg_left h hq).trans h')]
      exact mul_le_mul_of_nonneg_right h hx.1
    rw [max_eq_right h']
    linarith only [mul_le_mul_of_nonneg_left (le_max_right x ((1-x)*u)) (hd.pos _ hv).le]
  intro u hu v hv a b ha hb hab
  have hm := hd.convex hu hv ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  have hl (t : ℝ) (ht : t ∈ I) : project x t * x ≤ t ∧ project x t * (1-x) ≤ 1 := by
    have hp := (div_pos (hd.pos _ ht) (he _ ht)).le
    have e : project x t * max x ((1-x)*t) = t := div_mul_cancel₀ _ (he _ ht).ne'
    refine ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans_eq e,?_⟩
    apply le_of_mul_le_mul_right _ (hd.pos _ ht)
    rw [one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hp).trans_eq e
  conv_rhs => unfold project
  rw [le_div_iff₀ (he _ hm)]
  rcases le_total ((1-x)*(a*u+b*v)) x with h|h
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (hl u hu).1 ha,mul_le_mul_of_nonneg_left (hl v hv).1 hb]
  rw [max_eq_right h,← mul_assoc]
  apply mul_le_of_le_one_left (hd.pos _ hm).le
  linarith only [mul_le_mul_of_nonneg_left (hl u hu).2 ha,mul_le_mul_of_nonneg_left (hl v hv).2 hb,hab]

end Planar.MT

