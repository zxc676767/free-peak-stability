import JPRealize
import JAResult
import JPWeights

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

def AddLaw : Prop := ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
  MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
    ((JA.center x).prod (JA.center y)) (JA.center (x+y))

def array (γ : Fin m → ℝ) (x : Vec m) : Vec m := fun i => JA.out (γ i) (x i)

theorem array_meas {γ : Fin m → ℝ} (hγ : ∀ i, γ i ∈ Ioc (0:ℝ) 1) :
    Measurable (array γ) :=
  measurable_pi_lambda _ fun i =>
    (JA.spec (hγ i).1 (hγ i).2).meas.comp (measurable_pi_apply i)

theorem array_cert (h : AddLaw) (γ : Fin m → ℝ) (hγ : ∀ i, γ i ∈ Ioc (0:ℝ) 1) :
    Cert ((raw m).map (array γ)) (JA.center (∑ i, γ i)) (∑ i, γ i) (2*∑ i, γ i) := by
  induction m with
  | zero =>
    have he : array γ = id := funext fun _ => Subsingleton.elim _ _
    simp only [he,Measure.map_id,Finset.univ_eq_empty,Finset.sum_empty,JA.center_zero,mul_zero]
    exact void
  | succ k ih =>
    let β := fun i : Fin k => γ i.succ
    have hb (i : Fin k) : β i ∈ Ioc (0:ℝ) 1 := hγ _
    have hc := (of_spec (JA.spec (hγ 0).1 (hγ 0).2) (JA.score_mp (hγ 0).1)).prod (ih β hb)
    have hu := h (hγ 0).1.le (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hb i).1.le))
    rw [plus,hu.map_eq,← mul_add] at hc
    rw [Fin.sum_univ_succ]
    refine hc.pull (e:=hd k) ⟨⟨(hd k).measurable,?_⟩,(chart_hd k).vol,(chart_hd k).linear⟩
    have hf : MeasurePreserving (JA.out (γ 0)) CX.noise _ :=
      ⟨(JA.spec (hγ 0).1 (hγ 0).2).meas,rfl⟩
    have hg : MeasurePreserving (array β) (raw k) _ := ⟨array_meas hb,rfl⟩
    have he : hd k ∘ array γ = Prod.map (JA.out (γ 0)) (array β) ∘ hd k := by
      funext z
      simp only [Function.comp_apply,hd_apply]
      rfl
    rw [Measure.map_map (hd k).measurable (array_meas hγ),he]
    exact ((hf.prod hg).comp (chart_hd k).source).map_eq

def seqAux (r : ℕ) (β : ℝ) (n m : ℕ) (x : SeqR) : Vec m :=
  fun i => JA.out (weight r β n i) (x i)

theorem aux_meas (h : Rate r β) (hn : 0 < n) (m : ℕ) : Measurable (seqAux r β n m) :=
  (array_meas (γ:=fun i : Fin m => weight r β n i) (fun i => weight_good h hn i)).comp
    (pre_meas _)

theorem aux_cert (h : Rate r β) (hn : 0 < n) (H : AddLaw) (m : ℕ) :
    Cert (iidSeq.map (seqAux r β n m)) (JA.center (budget r β n m))
      (budget r β n m) (2*budget r β n m) := by
  let γ := fun i : Fin m => weight r β n i
  have hm (i : Fin m) : γ i ∈ Ioc (0:ℝ) 1 := weight_good h hn _
  have he : budget r β n m = ∑ i, γ i := (Fin.sum_univ_eq_sum_range (weight r β n) m).symm
  rw [he,show seqAux r β n m = array γ ∘ pre m from rfl,
    ← Measure.map_map (array_meas hm) (pre_meas _),(pre_mp _).map_eq]
  exact array_cert H γ hm

end Planar.JP
