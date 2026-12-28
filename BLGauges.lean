import BPBase
import BLGaugeShape
import BLLower
import BLSeparation

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

theorem linear_moment (n : ℕ) : moment n (T 0) 0 = (n.factorial : ℝ) := by
  have h := ref_mass (n:=n) (s:=0) (by simp)
  simp [normC] at h
  have hp : 0 < (n.factorial : ℝ) := by positivity
  field_simp at h
  exact h

theorem gauge_law (hn : 0 < n) (hk : 0 < k) (h : PR.Solid K) (h0 : 0 ∈ K)
    (hv : k * (n.factorial : ℝ) * volume.real K = 1) (z : Space n) :
    Gauge k (exponentialGauge k K z) := by
  let g := exponentialGauge k K z
  have he (t : ℝ) (ht : 0 < t) : {x | k * Real.exp (-t) ≤ g x} = shell K z t :=
    Set.ext (fun _ => gauge_level hk h h0 ht)
  obtain ⟨F,_,hm,ht⟩ := normalize hn (s:=0) (by simp) (T_arc 0)
  have hv' (t : ℝ) (hp : 0 < t) :
      k * volume.real {x | k * Real.exp (-t) ≤ g x} = (F t)^n := by
    rw [he t hp,shell_vol _ _ hp.le,ht,linear_moment]
    simp only [T,if_true]
    apply (eq_div_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mpr
    linear_combination t^n * hv
  have hu := gauge_usc hk h h0 z
  obtain ⟨hi,hg⟩ := PR.layer_mass hk hu.measurable (fun x => (gauge_bounds hk K z x).1)
    (fun x => (gauge_bounds hk K z x).2) (fun t hp => by
      change IsCompact {x | k * Real.exp (-t) ≤ g x}
      rw [he t hp];exact shell_compact h z _) hv' hm
  have hl : Law 0 g := ⟨fun x => (gauge_bounds hk K z x).1,hi,hg,hu,
    PR.shape_of_cost (gauge_cost hk h h0)⟩
  have hM := (gauge_peak hk h h0 z).2
  apply (gauge_iff hn).mpr
  refine ⟨hl,hM,?_⟩
  have hvf : ProfileOf g (T 0) := by
    intro t hp
    rw [level,show M g = k from hM,← ht]
    exact hv' t hp
  exact (moments hl hn (by simp) hvf).1.trans ((ref_avg (by simp)).trans (mu_log _))

/-- Identification with all gauges of the prescribed mass. The origin
is allowed to be on the boundary. -/
theorem gauges (hn : 0 < n) (hk : 0 < k) :
    Gauge k g ↔ ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ k * (n.factorial : ℝ) * volume.real K = 1 ∧
      g = exponentialGauge k K z := by
  constructor
  · rintro ⟨hg,he,w,hw⟩
    have hl := linear_model hg hw
    have hv := (model_volume hg (T_arc 0) hl).2
    obtain ⟨z,K,hK,h0,h⟩ := hl
    have hh := hv K z hK h
    rw [linear_moment,he,mul_right_comm] at hh
    refine ⟨z,K,hK,h0,hh,level_ext hk (fun x =>
      ⟨hg.nonneg x,(hg.M_eq.2 x).trans_eq he⟩) (gauge_bounds hk K z) ?_⟩
    intro t ht x
    rw [gauge_level hk hK h0 ht,← he]
    change x ∈ level g t ↔ x ∈ shell K z t
    rw [h t ht]
    simp [T,shell]
  · rintro ⟨z,K,hK,h0,hv,rfl⟩
    exact gauge_law hn hk hK h0 hv z

end Planar.BL
