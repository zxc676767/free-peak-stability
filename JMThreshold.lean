import JMProcess

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

open QB JP
variable {β : ℝ} {P : Measure SeqR} {q : Family}

theorem positive_weak (g : Series P q)
    (hv : Tendsto (fun n => varN P q n / n) atTop (𝓝 1)) :
    Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  obtain ⟨f,hf⟩ := prefixes g
  apply weak_of_cdf g.law_prob QE.normal_prob
  intro t
  rw [QE.normal_cdf,tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (positive g hv)
    (fun n => norm_nonneg _)
  intro n
  dsimp only
  rw [Real.norm_eq_abs,(hf n).2.2.2.2.1,(hf n).2.2.2.2.2]
  exact QC.kol_ge (hf n).1 t

/-- Among positive attainable variance ratios, only 1 guarantees a CLT
along every log-concave process with absolutely continuous projections. -/
theorem infinite_iff (hb : β ∈ Ioc (0:ℝ) 1) :
    (∀ (P : Measure SeqR) (p : Family) (g : Series P p), PL.LC P →
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A → P.map A ≪ volume) →
      Tendsto (fun n => varN P p n / n) atTop (𝓝 β) →
      Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob))) ↔ β = 1 := by
  constructor
  · intro hall
    by_contra ne
    obtain ⟨r,h⟩ := exists_rate hb.1 (lt_of_le_of_ne hb.2 ne)
    obtain ⟨p,g,_,hl,_,ha,_,_,hv,_,_,_,_,_,hf,_⟩ := original h
    exact hf (hall _ p g hl ha hv)
  rintro rfl _ _ g _ _ hv
  exact positive_weak g hv

/-- The analogous universal rate statement, with the variance prescribed exactly. -/
theorem finite_iff (hb : β ∈ Ioc (0:ℝ) 1) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f : Dimension.Space n → ℝ, ND.Law 0 f →
       BL.variance f = β*n → QC.kol f ≤ C/Real.sqrt (n:ℝ)) ↔ β = 1 := by
  constructor
  · intro hall
    by_contra ne
    obtain ⟨l,r,_,hd,hf⟩ := finite ⟨hb.1,lt_of_le_of_ne hb.2 ne⟩
    obtain ⟨C,hC⟩ := hall
    have ht := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
    obtain ⟨n,⟨hh,hs⟩,_,_,_,f,hg,_,hv,_,hk⟩ := ((hC.and (ht.eventually (gt_mem_nhds hd))).and hf).exists
    exact (not_lt.mpr (hk.trans (hh f hg hv))) hs
  rintro rfl
  obtain ⟨C,_,hC⟩ := QC.threshold
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro f hf hv
  have hp : 0 < (n:ℝ) := by positivity
  rw [one_mul] at hv
  have hh := hC n hn f hf (hv.symm ▸ hp)
  rw [hv,div_self hp.ne',sub_self,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0),add_zero,
    ← mul_div_assoc,mul_one] at hh
  exact hh

end Planar.JM
