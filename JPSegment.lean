import JPArray
import JPBudget
import JGDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

abbrev Input (n : ℕ) := Vec n × SeqR
def source (n : ℕ) := (JH.cond n).prod iidSeq
def block (r : ℕ) (β : ℝ) (n : ℕ) (x : Input n) : SeqR := fun i =>
  if i%r = 0 then if hi : groups r i < n then x.1 ⟨groups r i,hi⟩ else 0
  else JA.out (weight r β n (other r i)) (x.2 (other r i))

theorem block_meas (h : Rate r β) (hn : 0 < n) : Measurable (block r β n) := by
  apply measurable_pi_lambda
  intro i
  unfold block
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_const
  · exact (JA.spec (weight_good h hn _).1 (weight_good h hn _).2).meas.comp
      ((measurable_pi_apply _).comp measurable_snd)

def reorder (hr : 0 < r) (t : ℕ) : Vec t ≃ᵐ Vec (groups r t) × Vec (other r t) :=
  (perm (positions hr t)).trans (split _ _)

theorem reorder_chart (hr : 0 < r) (t : ℕ) :
    Chart (raw t) ((raw (groups r t)).prod (raw (other r t))) (reorder hr t) :=
  (chart_perm _).trans (chart_split _ _)

theorem reorder_apply (hr : 0 < r) (ht : t ≤ r*n) (z : Input n) :
    reorder hr t (pre t (block r β n z)) =
    (JG.take (groups_le hr ht) z.1,seqAux r β n (other r t) z.2) := by
  let u := pre t (block r β n z)
  have hx (i : Fin t) :
      perm (positions hr t) u (slot hr i) =
      Sum.elim (JG.take (groups_le hr ht) z.1) (seqAux r β n (other r t) z.2) (slot hr i) := by
    rw [perm_apply]
    have he : positions hr t (slot hr i) = i := (positions hr t).apply_symm_apply _
    rw [he]
    unfold u pre block slot
    by_cases hi : i.val%r=0
    · have hl := gm hr i.isLt
      rw [(step hr _).1,if_pos hi] at hl
      have hb : groups r i < n := lt_of_lt_of_le hl (groups_le hr ht)
      simp only [hi,if_true,dif_pos hb,dif_pos True.intro]
      rfl
    simp only [hi,if_false,dif_neg hi]
    rfl
  have he (y : Idx r t) : perm (positions hr t) u y =
      Sum.elim (JG.take (groups_le hr ht) z.1) (seqAux r β n (other r t) z.2) y := by
    obtain ⟨i,rfl⟩ := (positions hr t).symm.surjective y
    exact hx i
  exact Prod.ext (funext fun i => he (.inl i)) (funext fun i => he (.inr i))

def part (r : ℕ) (β : ℝ) (n t : ℕ) := (source n).map (pre t ∘ block r β n)

theorem part_cert (h : Rate r β) (hn : 0 < n) (ht : t ≤ r*n) (H : AddLaw)
    (hc : Cert (JG.law (groups_le h.r_pos ht)) R v a) :
    Cert (part r β n t) (plus R (JA.center (before r β n t)))
      (v + before r β n t) (a + 2*before r β n t) := by
  letI := JH.cond_prob hn
  have hm := aux_meas h hn (other r t)
  let f := JG.take (groups_le h.r_pos ht)
  have hf : MeasurePreserving f (JH.cond n) (JG.law (groups_le h.r_pos ht)) :=
    ⟨JG.take_meas _,rfl⟩
  have hg : MeasurePreserving (seqAux r β n (other r t)) iidSeq _ := ⟨hm,rfl⟩
  have e := reorder_chart h.r_pos t
  refine (hc.prod (aux_cert h hn H _)).pull (e:=reorder h.r_pos t)
    ⟨⟨(reorder h.r_pos t).measurable,?_⟩,e.vol,e.linear⟩
  rw [part,Measure.map_map (reorder h.r_pos t).measurable ((pre_meas _).comp (block_meas h hn)),
    ← (hf.prod hg).map_eq]
  exact congrArg (fun g => (source n).map g) (funext (reorder_apply h.r_pos ht))

end Planar.JP
