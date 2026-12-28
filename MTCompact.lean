import MTSelection

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


def fiber (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ) (m : ℕ → ℝ) :=
  {R | Adm I R ∧ ∀ i < k, mom I n w (η i) R = m i}

def values (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ) (m : ℕ → ℝ) :=
  mom I n w (η k) '' fiber I n w η k m

theorem System.mom_limit (h : System I n w η k) (hi : i ≤ k) {P : ℕ → ℝ → ℝ}
    (hP : ∀ l, Adm I (P l)) (hm : ∀ l, mom I n w (η 0) (P l) = 1)
    (hl : ∀ x ∈ I, Tendsto (fun l => P l x) atTop (𝓝 (R x))) :
    Tendsto (fun l => mom I n w (η i) (P l)) atTop (𝓝 (mom I n w (η i) R)) := by
  obtain ⟨C,_,hb⟩ := h.uniform
  apply tendsto_integral_of_dominated_convergence
    (fun t => C^n*((1+t)^n * |η i t| * w t))
    (fun l => (h.mom_int hi (hP l)).aestronglyMeasurable)
    ((h.int i hi).integrable.const_mul (C^n))
  · intro l
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ((hP l).nn _ ht) n),
      abs_of_pos (h.wp _ ht)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((hP l).nn _ ht) (hb _ (hP l) (hm l) t ht) n)
      (abs_nonneg _)) (h.wp _ ht).le).trans_eq ?_
    rw [mul_pow];ring
  · filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    exact (tendsto_const_nhds.mul ((hl t ht).pow n)).mul tendsto_const_nhds

variable {m : ℕ → ℝ}

theorem compact (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1) :
    IsCompact (values I n w η k m) := by
  apply IsSeqCompact.isCompact
  intro u hu
  change ∀ l, ∃ R, R ∈ fiber I n w η k m ∧ mom I n w (η k) R = u l at hu
  choose P hf he using hu
  have ha := fun l => (hf l).1
  have hn := fun l => ((hf l).2 0 hk).trans hm
  obtain ⟨C,hc,hb⟩ := h.uniform
  obtain ⟨R,hr,φ,hφ,hl⟩ := selection h.dom ha hc (fun l => hb _ (ha l) (hn l))
  have hv := fun i hi => h.mom_limit (i:=i) hi (fun l => ha (φ l)) (fun l => hn (φ l)) hl
  refine ⟨mom I n w (η k) R,⟨R,⟨hr,?_⟩,rfl⟩,φ,hφ,?_⟩
  · intro i hi
    exact tendsto_nhds_unique (hv i hi.le)
      (tendsto_const_nhds.congr' (.of_forall fun l => ((hf (φ l)).2 i hi).symm))
  exact (hv k le_rfl).congr' (.of_forall fun l => he (φ l))

theorem mom_congr (h : System I n w η k) (he : EqOn R S I) (i : ℕ) :
    mom I n w (η i) R = mom I n w (η i) S := by
  apply setIntegral_congr_fun h.dom.isOpen.measurableSet
  intro t ht
  simp only [he ht]

end Planar.MT
