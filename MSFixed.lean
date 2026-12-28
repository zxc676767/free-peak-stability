import MSCross
import MSExpansion

/-! The cofactor test has a fixed sign against the density difference.
A nonzero value at the terminal witness makes the integral strict. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

theorem pos_pair (hx : x ≠ 0) (hy : y ≠ 0) : 0 < x*y ↔ (0 < x ↔ 0 < y) := by
  have h₁ : x < 0 ↔ ¬0 < x := ⟨fun e => not_lt.mpr e.le,fun h => lt_of_le_of_ne (not_lt.mp h) hx⟩
  have h₂ : y < 0 ↔ ¬0 < y := ⟨fun e => not_lt.mpr e.le,fun h => lt_of_le_of_ne (not_lt.mp h) hy⟩
  rw [mul_pos_iff,h₁,h₂]
  tauto

theorem pos_on (ho : IsOpen I) (hc : ContinuousOn D I) (hi : IntegrableOn D I)
    (hx : x ∈ I) (he : D x ≠ 0) (hn : ∀ y ∈ I, 0 ≤ D y) :
    0 < ∫ y in I, D y := by
  have ha : 0 ≤ᵐ[volume.restrict I] D :=
    (ae_restrict_mem ho.measurableSet).mono (fun y hy => hn y hy)
  refine lt_of_le_of_ne (integral_nonneg_of_ae ha) (fun h => he ?_)
  exact Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae ha hi).mp h.symm)
    ho hc continuousOn_const hx

theorem integral_sign {P : Prop} (ho : IsOpen I) (hc : ContinuousOn D I)
    (hi : IntegrableOn D I) (hx : x ∈ I) (he : D x ≠ 0)
    (hs : ∀ y ∈ I, D y ≠ 0 → (0 < D y ↔ P)) :
    (∫ y in I, D y) ≠ 0 ∧ (0 < (∫ y in I, D y) ↔ P) := by
  by_cases h : P
  · have hp := pos_on ho hc hi hx he fun y hy => by
      rcases eq_or_ne (D y) 0 with e|e
      · exact e.ge
      exact ((hs y hy e).mpr h).le
    exact ⟨hp.ne',iff_of_true hp h⟩
  have hp := pos_on ho hc.neg hi.neg hx (neg_ne_zero.mpr he) (fun y hy => by
    exact neg_nonneg.mpr (not_lt.mp (fun h' => h ((hs y hy h'.ne').mp h'))))
  change 0 < (∫ y in I, -D y) at hp
  rw [integral_neg,neg_pos] at hp
  exact ⟨hp.ne,iff_of_false (not_lt.mpr hp.le) h⟩

theorem pow_gap (h : System I n w η k) (hr : Adm I R) (hs : Adm I S)
    (hy : y ∈ I) (hl : lit (R-S) d y) :
    R y ^ n - S y ^ n ≠ 0 ∧ (0 < R y ^ n - S y ^ n ↔ d = true) := by
  have h₁ := pow_lt_pow_iff_left₀ (hr.nn y hy) (hs.nn y hy) h.dim.ne'
  have h₂ := pow_lt_pow_iff_left₀ (hs.nn y hy) (hr.nn y hy) h.dim.ne'
  cases d
  · have he := sub_neg.mpr (h₁.mpr (sub_neg.mp hl))
    exact ⟨he.ne,iff_of_false (not_lt.mpr he.le) (by decide)⟩
  have he := sub_pos.mpr (h₂.mpr (sub_pos.mp hl))
  exact ⟨he.ne',iff_of_true he rfl⟩

theorem fixed_sign (h : System I n w η k) (hm : m ≤ k)
    (hr : Adm I R) (hs : Adm I S) (hc : MaxChain I (R-S) m b x) :
    ∃ u : Fin m → ℝ, StrictMono u ∧ (∀ i, u i ∈ I) ∧
    test η u n w R S x ≠ 0 ∧
    ∀ y ∈ I, test η u n w R S y ≠ 0 →
      (0 < test η u n w R S y ↔ (b = true ↔ orient I η (m+1))) := by
  obtain ⟨u,hu,hi,hx,hh⟩ := hc.separators h.dom ((hr.cont h.dom).sub (hs.cont h.dom))
  have hm' : m+1 ≤ k+1 := by omega
  have hu' := push_strict hu hx
  have hi' := push_mem hi hc.1.mem
  have ho := V_ordered h hm' hu' hi'
  refine ⟨u,hu,hi,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (V_ne h hm' hi' hu'.injective)
      (pow_gap h hr hs hc.1.mem hc.1.sign).1) (h.wp _ hc.1.mem).ne'
  intro y hy hne
  have h₁ : ∀ i, u i ≠ y := by
    intro i he
    subst y
    exact hne (by rw [test,V_root u i,zero_mul,zero_mul])
  have h₂ : (R-S) y ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp (show R y - S y = 0 from he)
    exact hne (by rw [test,he',sub_self,mul_zero,zero_mul])
  have hd : ∃ d, lit (R-S) d y := by
    rcases lit.cases h₂ true with e|e
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  obtain ⟨d,hd⟩ := hd
  have hv := hh _ (V_alt h hm hu hi) y hy h₁ d hd
  have hv' := V_ne h hm' (push_mem hi hy) (push_inj hu.injective h₁)
  obtain ⟨hp,hp'⟩ := pow_gap h hr hs hy hd
  rw [test,mul_pos_iff_of_pos_right (h.wp _ hy),pos_pair hv' hp,hv,hp',ho]
  cases b <;> cases d <;> simp

end Planar.MT
