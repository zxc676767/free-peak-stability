import JGDensity
import JABeta
import JANat

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def pair (h : k ≤ n) (x : Vec n) := (S k (take h x) / S n x, S n x)

theorem S_law (hn : 0 < n) : MeasurePreserving (S n) (raw n) (JA.law n) := by
  refine ⟨S_meas _,?_⟩
  rw [S_gammaSucc hn,← JA.law_succ,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]

theorem pair_raw (hk : 0 < k) (h : k < n) : MeasurePreserving (pair h.le) (raw n)
    ((JA.betaLaw k (n-k:ℕ)).prod (JA.law n)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hm : 0 < m := by omega
  have hp := (JA.beta_gamma (by positivity : 0 < (k:ℝ)) (by positivity : 0 < (m:ℝ))).comp
    (((S_law hk).prod (S_law hm)).comp (chart_cut _ _).source)
  rw [Nat.add_sub_cancel_left,Nat.cast_add]
  convert hp using 1
  funext x
  simp only [pair,take_cast,S_cut,Function.comp_apply,Prod.map]
  rfl

theorem prod_smul {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    μ.prod (c • ν) = c • μ.prod ν := by
  ext A hA
  simp only [Measure.smul_apply,Measure.prod_apply hA,smul_eq_mul,lintegral_const_mul' _ _ hc]

theorem pair_cond (hk : 0 < k) (h : k < n) : MeasurePreserving (pair h.le) (JH.cond n)
    ((JA.betaLaw k (n-k:ℕ)).prod ((JH.cond n).map (S n))) := by
  have hn := hk.trans h
  have hm : 0 < n-k := by omega
  letI := JA.beta_prob (by positivity : 0 < (k:ℝ)) (by positivity : 0 < ((n-k:ℕ):ℝ))
  have ha := pair_raw hk h
  have hp := (ha.restrict_preimage (MeasurableSet.univ.prod
    (measurableSet_Iic (a:= (n:ℝ))))).smul_measure (ENNReal.ofReal (JH.F n n))⁻¹
  have e : pair h.le ⁻¹' (univ ×ˢ Iic (n:ℝ)) = {x | S n x ≤ n} := by
    ext x;simp [pair]
  have hi := (S_law hn).restrict_preimage (measurableSet_Iic (a:= (n:ℝ)))
  have he : {x | S n x ≤ n} = S n ⁻¹' Iic (n:ℝ) := rfl
  rw [e,← Measure.prod_restrict,Measure.restrict_univ] at hp
  have hc : (ENNReal.ofReal (JH.F n n))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (F_pos hn)).ne'
  rw [JH.cond,Measure.map_smul,he,hi.map_eq,prod_smul hc]
  exact hp

end Planar.JG
