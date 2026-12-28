import QIProcess

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PL
open QP
variable {P : Measure SeqR} [IsProbabilityMeasure P]


def LC (P : Measure SeqR) : Prop :=
  ∀ A B : Set SeqR, IsCompact A → IsCompact B → ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
    P.real A ^ a * P.real B ^ b ≤
      P.real (Set.image2 (fun x y => a • x + b • y) A B)

theorem pre_cont (n : ℕ) : Continuous (pre n) :=
  continuous_pi fun i => continuous_apply i.val

theorem prefix_tendsto {A : Set SeqR} (hA : IsCompact A) :
    Tendsto (fun n => (P.map (pre n)).real (pre n '' A)) atTop (𝓝 (P.real A)) := by
  let S := fun n => pre n ⁻¹' (pre n '' A)
  have hm (n) : MeasurableSet (pre n '' A) := (hA.image (pre_cont n)).measurableSet
  have ha : Antitone S := by
    intro n m hnm x hx
    rcases hx with ⟨y,hy,he⟩
    refine ⟨y,hy,?_⟩
    ext i
    exact congrFun he ⟨i.val,lt_of_lt_of_le i.isLt hnm⟩
  have he : (⋂ n, S n) = A := by
    apply Subset.antisymm
    · intro x hx
      have hh (n) : ∃ y ∈ A, pre n y = pre n x := (mem_iInter.mp hx) n
      choose y hy hy' using hh
      have ht : Tendsto y atTop (𝓝 x) := by
        apply tendsto_pi_nhds.mpr
        intro i
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop i] with n hn
        exact (congrFun (hy' n) ⟨i,hn⟩).symm
      exact hA.isClosed.mem_of_tendsto ht (Eventually.of_forall hy)
    exact fun x hx => mem_iInter.mpr fun n => ⟨x,hx,rfl⟩
  have hi := tendsto_measure_iInter_atTop (μ:=P)
    (fun n => ((pre_meas n) (hm n)).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he] at hi
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hi).congr' ?_
  filter_upwards with n
  rw [Measure.real,Measure.map_apply (pre_meas n) (hm n)]
  rfl

theorem image2_compact {A B : Set SeqR} (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ) :
    IsCompact (Set.image2 (fun x y => a • x + b • y) A B) := by
  have he : Set.image2 (fun x y => a • x + b • y) A B =
      (fun z : SeqR × SeqR => a • z.1 + b • z.2) '' (A ×ˢ B) := by
    ext x
    constructor
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
    rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
    exact ⟨p,hp,q,hq,rfl⟩
  rw [he]
  exact (hA.prod hB).image (by fun_prop)

theorem image2_pre (A B : Set SeqR) (a b : ℝ) (n : ℕ) :
    pre n '' (Set.image2 (fun x y => a • x + b • y) A B) =
      Set.image2 (fun x y => a • x + b • y) (pre n '' A) (pre n '' B) := by
  ext x
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩

theorem infinite
    (h : ∀ n, 0 < n → ∀ A B : Set (Vec n), IsCompact A → IsCompact B →
      ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
        (P.map (pre n)).real A ^ a * (P.map (pre n)).real B ^ b ≤
          (P.map (pre n)).real (Set.image2 (fun x y => a • x + b • y) A B)) : LC P := by
  intro A B hA hB a b ha hb hab
  have h₁ := (Real.continuousAt_rpow_const (P.real A) a
    (Or.inr ha.le)).tendsto.comp (prefix_tendsto hA)
  have h₂ := (Real.continuousAt_rpow_const (P.real B) b
    (Or.inr hb.le)).tendsto.comp (prefix_tendsto hB)
  refine le_of_tendsto_of_tendsto (h₁.mul h₂)
    (prefix_tendsto (image2_compact hA hB a b)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [image2_pre]
  exact h n hn _ _ (hA.image (pre_cont n)) (hB.image (pre_cont n)) a b ha hb hab

end Planar.PL
