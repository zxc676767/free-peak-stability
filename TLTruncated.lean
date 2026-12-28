import TLRealize
import TPModel

/-! Explicit truncation of the power gauge. The body need only
contain the origin, which may lie on its boundary. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension BL
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
variable {K : Set (Space n)} {z x : Space n}

def truncated (s m a : ℝ) (K : Set (Space n)) (z : Space n) :=
  if a = 0 then (shell K z 1).indicator (fun _ => m)
  else (shell K z a).indicator (TD.gauge s m K z)

theorem truncated_bounds (hm : 0 < m) (s a : ℝ) (K : Set (Space n)) (z x : Space n) :
    0 ≤ truncated s m a K z x ∧ truncated s m a K z x ≤ m := by
  by_cases ha : a = 0
  · rw [truncated,if_pos ha]
    by_cases hx : x ∈ shell K z 1
    · rw [indicator_of_mem hx]; exact ⟨hm.le,le_rfl⟩
    rw [indicator_of_not_mem hx]; exact ⟨le_rfl,hm.le⟩
  rw [truncated,if_neg ha]
  by_cases hx : x ∈ shell K z a
  · rw [indicator_of_mem hx]; exact TD.bounds hm s K z x
  rw [indicator_of_not_mem hx]; exact ⟨le_rfl,hm.le⟩

theorem truncated_peak (hm : 0 < m) (s a : ℝ) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space n) :
    truncated s m a K z z = m ∧ M (truncated s m a K z) = m := by
  have hz (r : ℝ) : z ∈ shell K z r := ⟨0,h0,by simp⟩
  have he : truncated s m a K z z = m := by
    unfold truncated
    split
    · rw [indicator_of_mem (hz 1)]
    rw [indicator_of_mem (hz a)]
    exact (TD.peak_gauge hm s h h0 z).1
  refine ⟨he,IsGreatest.csSup_eq ⟨⟨z,he⟩,?_⟩⟩
  rintro _ ⟨x,rfl⟩
  exact (truncated_bounds hm s a K z x).2

theorem truncated_level (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K)
    (ha : a ∈ insert 0 (interval s)) (ht : 0 < t) :
    m * Real.exp (-t) ≤ truncated s m a K z x ↔ x ∈ shell K z (shape s a t) := by
  have hp : 0 < m * Real.exp (-t) := mul_pos hm (Real.exp_pos _)
  rcases ha with rfl|ha
  · rw [truncated,shape,if_pos rfl,if_pos rfl]
    by_cases hx : x ∈ shell K z 1
    · rw [indicator_of_mem hx]
      exact iff_of_true (mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ht.le))) hx
    rw [indicator_of_not_mem hx]
    exact iff_of_false (not_le.mpr hp) hx
  rw [truncated,shape,if_neg ha.1.ne',if_neg ha.1.ne',BP.low]
  have he : m * Real.exp (-t) ≤ (shell K z a).indicator (TD.gauge s m K z) x ↔
      x ∈ shell K z (Ref.T s t) ∧ x ∈ shell K z a := by
    by_cases hx : x ∈ shell K z a
    · rw [indicator_of_mem hx,TD.level_gauge hm h h0 ht,and_iff_left hx]
    rw [indicator_of_not_mem hx]
    exact iff_of_false (not_le.mpr hp) (fun q => hx q.2)
  rw [he]
  rcases le_total (Ref.T s t) a with he|he
  · rw [min_eq_left he]
    exact ⟨And.left,fun h' => ⟨h',shell_mono h h0 (Ref.T_pos s ht) he h'⟩⟩
  rw [min_eq_right he]
  exact ⟨And.right,fun h' => ⟨shell_mono h h0 ha.1 he h',h'⟩⟩

theorem usc_cut (hf : UpperSemicontinuous f) (hc : IsClosed K) (hn : ∀ x, 0 ≤ f x) :
    UpperSemicontinuous (K.indicator f) := by
  rw [upperSemicontinuous_iff_isClosed_preimage] at hf ⊢
  intro c
  by_cases h : c ≤ 0
  · have he : K.indicator f ⁻¹' Ici c = univ := by
      apply eq_univ_of_forall
      intro x
      exact h.trans (indicator_nonneg (fun x _ => hn x) x)
    rw [he]
    exact isClosed_univ
  have he : K.indicator f ⁻¹' Ici c = K ∩ f ⁻¹' Ici c := by
    ext x
    by_cases hx : x ∈ K <;> simp [indicator,hx,h]
  rw [he]
  exact hc.inter (hf _)

theorem cost_cut (hf : ConvexOn ℝ (positive f) (fun x => Ref.T s (-Real.log (f x))))
    (hc : Convex ℝ K) :
    ConvexOn ℝ (positive (K.indicator f))
      (fun x => Ref.T s (-Real.log (K.indicator f x))) := by
  have he : positive (K.indicator f) = positive f ∩ K := by
    ext x
    by_cases hx : x ∈ K <;> simp [positive,indicator,hx]
  rw [he]
  refine ⟨hf.1.inter hc,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [indicator_of_mem hx.2,indicator_of_mem hy.2,
    indicator_of_mem (hc hx.2 hy.2 ha hb hab)]
  exact hf.2 hx.1 hy.1 ha hb hab

theorem shell_convex (h : PR.Solid K) (ha : 0 < a) (z : Space n) :
    Convex ℝ (shell K z a) := by
  intro x hx y hy b c hb hc he
  have hh := BL.shell_mix h ha ha hb hc he hx hy
  rwa [← add_mul,he,one_mul] at hh

end Planar.TL
