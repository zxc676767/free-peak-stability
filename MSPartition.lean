import MSCut
import MSDet

/-! One separator per change, with a universal matching property
for signs of tests that alternate across the separators. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def band (a x y : ℝ) : Prop := (a < x ∧ a < y) ∨ (x < a ∧ y < a)

structure Alternates (I : Set ℝ) (u : Fin m → ℝ) (P : ℝ → Prop) : Prop where
  same : ∀ x ∈ I, ∀ y ∈ I, (∀ i, band (u i) x y) → (P x ↔ P y)
  jump : ∀ x ∈ I, ∀ y ∈ I, ∀ i, x < u i → u i < y →
    (∀ j, j ≠ i → band (u j) x y) → (P x ↔ ¬ P y)

variable {u : Fin m → ℝ} {P : ℝ → Prop} {t : ℝ}

theorem Alternates.before (hp : Alternates I (push u t) P) :
    Alternates (I ∩ Iio t) u P := by
  constructor
  · intro x hx y hy h
    apply hp.same x hx.1 y hy.1
    intro i
    cases i using Fin.lastCases with
    | last => rw [push_last]; exact Or.inr ⟨hx.2,hy.2⟩
    | cast i => simpa using h i
  intro x hx y hy i hxi hiy h
  apply hp.jump x hx.1 y hy.1 i.castSucc (by simpa) (by simpa)
  intro j hj
  cases j using Fin.lastCases with
  | last => rw [push_last]; exact Or.inr ⟨hx.2,hy.2⟩
  | cast j => simpa using h j (mt (congrArg Fin.castSucc) hj)

theorem MaxChain.separators (h : MaxChain I D m b x) (hd : Dom I) (hc : ContinuousOn D I) :
    ∃ u : Fin m → ℝ, StrictMono u ∧ (∀ i, u i ∈ I) ∧ (∀ i, u i < x) ∧
    ∀ (P : ℝ → Prop), Alternates I u P →
      ∀ y ∈ I, (∀ i, u i ≠ y) → ∀ d, lit D d y → (P y ↔ (d = b ↔ P x)) := by
  induction m generalizing I b x with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro P hp y hy _ d hs
    have he : d = b := by
      apply Classical.byContradiction; intro hn
      have hdb : (!d) = b := by cases d <;> cases b <;> first | rfl | exact (hn rfl).elim
      have hbd : (!b) = d := by rw [← hdb]; simp
      have hyx := h.tail hy (hbd.symm ▸ hs)
      exact h.2 ((show Chain I D 0 d y from ⟨hy,hs⟩).add h.1.mem hyx (hdb.symm ▸ h.1.sign))
    simp only [he,eq_self_iff_true,true_iff]
    exact hp.same y hy x h.1.mem (fun i => Fin.elim0 i)
  | succ m ih =>
    obtain ⟨t,z,ht,htx,hd',hz,hl⟩ := h.peel hd hc
    obtain ⟨u,hu,hi,huz,hh⟩ := ih hz hd' (hc.mono inter_subset_left)
    have hzt : z < t := hz.1.mem.2
    have hut (i) := (huz i).trans hzt
    refine ⟨push u t,push_strict hu hut,push_mem (fun i => (hi i).1) ht,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using htx
      | cast i => simpa using (hut i).trans htx
    intro P hp y hy hne d hs
    have hty : t ≠ y := by simpa using hne (Fin.last _)
    rcases lt_or_gt_of_ne hty with hty'|hyt
    · have he : d = b := by
        apply Classical.byContradiction; intro hn
        have hbd : (!b) = d := by cases d <;> cases b <;> first | rfl | exact (hn rfl).elim
        exact (asymm hty' (hl y hy (hbd.symm ▸ hs)))
      simp only [he,eq_self_iff_true,true_iff]
      apply hp.same y hy x h.1.mem
      intro i
      cases i using Fin.lastCases with
      | last => rw [push_last]; exact Or.inl ⟨hty',htx⟩
      | cast i => rw [push_cast]; exact Or.inl ⟨(hut i).trans hty',(hut i).trans htx⟩
    have hzx : P z ↔ ¬P x := by
      apply hp.jump z hz.1.mem.1 x h.1.mem (Fin.last _) (by simpa) (by simpa)
      intro i hi'
      cases i using Fin.lastCases with
      | last => exact (hi' rfl).elim
      | cast i => rw [push_cast]; exact Or.inl ⟨huz i,(hut i).trans htx⟩
    have hyz := hh P hp.before y ⟨hy,hyt⟩ (fun i => by simpa using hne i.castSucc) d hs
    rw [hyz,hzx]
    cases b <;> cases d <;> simp

end Planar.MT
