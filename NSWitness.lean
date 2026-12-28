import NSCriterion
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def fit (s : ℝ) (K : ℝ → Set (Space n)) (a : ℝ) :=
  ∃ p : Space n, ∃ C : Set (Space n), PR.Solid C ∧ 0∈C ∧ NT.poly C ∧ loss s K p C < a

theorem fit_iff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K) :
    fit s K a ↔ price s K < a := by
  obtain ⟨p,C,_,hc,h₀,_⟩ := TD.attained (realize hn hs h).1 hn hs
  obtain ⟨U,hu,_⟩ := NT.poly_model_approx hn hs hc h₀ p
  constructor
  · rintro ⟨q,D,hd,hz,_,hl⟩
    rw [←price_eq hn hs h]
    obtain ⟨hg,_,he⟩ := NT.model_law hn hs hd hz q
    exact lt_of_le_of_lt ((FP.upper hg he).trans_eq (match_cost hn hs h hd hz q)) hl
  intro hl
  unfold price at hl
  obtain ⟨_,⟨q,D,hd,hz,hP,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
    (s:={x | ∃ p : Space n, ∃ C : Set (Space n), PR.Solid C ∧ 0∈C ∧ NT.poly C ∧ loss s K p C = x})
    ⟨_,p,U 0,(hu 0).1,(hu 0).2.1,(hu 0).2.2,rfl⟩ hl
  exact ⟨q,D,hd,hz,hP,hx⟩

theorem point_le_game (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {ε : ℝ} (hp : 0≤ε) (hK : Flow K) (hP : NR.Planes K) (he : energy s K ≤ ε) :
    price s K ≤ game n s ε := by
  rw [game_eq hn hs,←price_eq hn hs hK]
  exact (poly_bounds hn hs h hp).2.2 K hK hP ((parameters hn hs hK).2.2.le.trans he)

theorem high_game (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {ε : ℝ} (hp : 0<ε) (ha : 0<a) :
    a < normalized (game n s) ε ↔
      ∃ K : ℝ → Set (Space n), Flow K ∧ NR.Planes K ∧ energy s K ≤ ε ∧
        a*Real.sqrt ε < price s K := by
  rw [normalized,lt_div_iff₀ (Real.sqrt_pos.mpr hp)]
  constructor
  · intro hl
    unfold game at hl
    obtain ⟨x,hx,hi⟩ := exists_lt_of_lt_csSup (s:=insert (0:ℝ) {x | ∃ K : ℝ → Set (Space n), Flow K ∧ NR.Planes K ∧ energy s K ≤ ε ∧ price s K = x}) ⟨0,Or.inl rfl⟩ hl
    rcases hx with rfl|⟨K,hK,hP,he,rfl⟩
    · exact ((not_lt.mpr (mul_pos ha (Real.sqrt_pos.mpr hp)).le) hi).elim
    exact ⟨K,hK,hP,he,hi⟩
  rintro ⟨K,hK,hP,he,hi⟩
  exact hi.trans_le (point_le_game hn hs h hp.le hK hP he)

theorem upper_iff (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) {c : ℝ} (hc : 0<c) :
    ceiling n s u v ≤ c ↔
      ∀ b>c, ∃ ρ>0, ∀ K : ℝ → Set (Space n), Flow K → NR.Planes K →
        energy s K ∈ Ioo 0 ρ → fit s K (b*Real.sqrt (energy s K)) := by
  have hn' : 0<n := by omega
  rw [(sharp_bound_iff hn hs h c).1]
  constructor
  · intro hu b hb
    obtain ⟨ρ,hρ,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu b hb)
    refine ⟨ρ,hρ,?_⟩
    intro K hK hP he
    rw [fit_iff hn' hs hK]
    exact lt_of_le_of_lt (point_le_game hn' hs h he.1.le hK hP le_rfl)
      ((div_lt_iff₀ (Real.sqrt_pos.mpr he.1)).mp (h' he))
  intro H b hb
  obtain ⟨x,hx,hx'⟩ := exists_between hb
  obtain ⟨ρ,hρ,h'⟩ := H x hx
  have hp := hc.trans hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with ε hε he
  have hε' : 0<ε := hε
  apply lt_of_le_of_lt _ hx'
  by_contra! hlt
  obtain ⟨K,hK,hP,hv,hd⟩ := (high_game hn' hs h hε' hp).mp hlt
  have hf := (realize hn' hs hK).1
  have eq : V.errorV s (density s K) = energy s K := (parameters hn' hs hK).2.2
  have h₀ : 0≤energy s K := eq ▸ sub_nonneg.mpr (hf.var_sharp hn' hs).1
  rcases h₀.eq_or_lt with hz|hz
  · rw [←price_eq hn' hs hK] at hd
    have htd := (V.zero_dist hf hn' hs).mpr (eq.trans hz.symm)
    exact (not_lt.mpr ((FP.bounds hf hn' hs).2.trans_eq htd)) ((mul_pos hp (Real.sqrt_pos.mpr hε')).trans hd)
  have hi := (fit_iff hn' hs hK).mp (h' K hK hP ⟨hz,hv.trans_lt he⟩)
  exact (not_le.mpr hd) (hi.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hp.le))

theorem lower_iff (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (c : ℝ) :
    c ≤ NC.floor n s u v ↔
      ∀ b<c, 0<b → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ K : ℝ → Set (Space n),
        Flow K ∧ NR.Planes K ∧ energy s K ≤ ε ∧ ¬fit s K (b*Real.sqrt ε) := by
  have hn' : 0<n := by omega
  rw [(sharp_bound_iff hn hs h c).2]
  constructor
  · intro hl b hb hp
    filter_upwards [self_mem_nhdsWithin,hl b hb] with ε hε he
    obtain ⟨K,hK,hP,hv,hd⟩ := (high_game hn' hs h (show 0<ε from hε) hp).mp he
    exact ⟨K,hK,hP,hv,fun hf => (not_lt.mpr hd.le) ((fit_iff hn' hs hK).mp hf)⟩
  intro hl b hb
  by_cases h₀ : b<0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [normalized,game_eq hn' hs]
    exact h₀.trans_le (div_nonneg (poly_bounds hn' hs h (show 0<ε from hε).le).1 (Real.sqrt_nonneg _))
  obtain ⟨x,hx,hx'⟩ := exists_between hb
  filter_upwards [self_mem_nhdsWithin,hl x hx' (lt_of_le_of_lt (le_of_not_gt h₀) hx)] with ε hε he
  obtain ⟨K,hK,hP,hv,hd⟩ := he
  have hp : 0<ε := hε
  rw [fit_iff hn' hs hK] at hd
  exact hx.trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    ((le_of_not_gt hd).trans (point_le_game hn' hs h hp.le hK hP hv)))
end Planar.NS
