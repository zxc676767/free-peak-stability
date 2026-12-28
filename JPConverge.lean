import JPEnd
import JPSkew
import JACoupled
import JHNormalThird
import JHDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

variable {p : Family}

def limit (r : ℕ) (β : ℝ) := JH.limitLaw (u' r β) (v' r β)
instance lim_prob : IsProbabilityMeasure (limit r β) := JH.limit_prob _ _

theorem cdf_limit (h : Rate r β) (g : Series (path r β) p) (x : ℝ) :
    Tendsto (fun j => (laws (path r β) p (endAt r j)).real (Iic x))
      atTop (𝓝 ((limit r β).real (Iic x))) := by
  obtain ⟨P,hp,hi,ht,he⟩ := block_scale h g
  simp_rw [he]
  exact JA.coupled hp hi ht width_tendsto (size_top h) (scale_top h)
    (u_mem h).1 (v_pos h) (u_limit h) (v_limit h) x

theorem weak_limit (h : Rate r β) (g : Series (path r β) p) :
    Tendsto (g.normalized ∘ endAt r) atTop (𝓝 (asProb (limit r β) lim_prob)) :=
  weak_of_cdf (fun j => g.law_prob (endAt r j)) _ (cdf_limit h g)

theorem third_moments (h : Rate r β) (g : Series (path r β) p) :
    Tendsto (fun j => ∫ x, x^3 ∂laws (path r β) p (endAt r j))
      atTop (𝓝 ((v' r β)^3*skew)) := by
  apply (third_limit h).congr'
  filter_upwards with j
  obtain ⟨hv,ht,_⟩ := endpoint h g j
  rw [normalized_third g,hv,ht]
  rfl

theorem not_small (h : Rate r β) (g : Series (path r β) p) :
    ¬ Tendsto (fun n => thirdN (path r β) p n / (Real.sqrt n)^3) atTop (𝓝 0) := by
  intro hc
  have he := (third_moments h g).mul_const (Real.sqrt β ^ 3)
  have ht : Tendsto (fun j => thirdN (path r β) p (endAt r j) / Real.sqrt (endAt r j)^3) atTop
      (𝓝 ((v' r β)^3*skew * Real.sqrt β ^ 3)) := by
    apply he.congr'
    filter_upwards with j
    have hp := h.pos
    have hn := end_pos h j
    rw [normalized_third g,(endpoint h g j).1,Real.sqrt_mul hp.le,mul_pow]
    field_simp
    ring
  have hz := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (v_pos h) 3) JH.third_limit_neg)
    (pow_pos (Real.sqrt_pos.mpr h.pos) 3)
  exact hz.ne (tendsto_nhds_unique ht (hc.comp (end_strict h).tendsto_atTop))

theorem fail_clt (h : Rate r β) (g : Series (path r β) p) :
    ¬ Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  intro ht
  have he := tendsto_nhds_unique (weak_limit h g) (ht.comp (end_strict h).tendsto_atTop)
  have hn := JH.limit_nongaussian (u' r β) (v_pos h) 0 1
  simp only [one_mul,zero_add] at hn
  have hh : JH.limitLaw (u' r β) (v' r β) = QE.normal :=
    congrArg (fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) he
  exact hn (by rw [hh];exact Measure.map_id.symm)

end Planar.JP
