import TPCost
import BPRefMoment

/-! Normalization, characterization of all same-peak gauges by equality
of the mean, and identification of their lifted density. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem gauge_law (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (h : PR.Solid K) (h0 : 0 ∈ K)
    (hv : m * volume.real K * moment n (T s) 0 = 1) (z : Space n) :
    Law s (gauge s m K z) ∧ M (gauge s m K z) = m ∧
      mean (gauge s m K z) = Center.mu n s := by
  let g := gauge s m K z
  have he (t : ℝ) (ht : 0 < t) : {x | m * Real.exp (-t) ≤ g x} = shell K z (T s t) :=
    Set.ext fun _ => level_gauge hm h h0 ht
  obtain ⟨F,_,hm',ht⟩ := normalize hn hs (T_arc s)
  have hv' (t : ℝ) (hp : 0 < t) :
      m * volume.real {x | m * Real.exp (-t) ≤ g x} = (F t)^n := by
    rw [he t hp,shell_vol _ _ (T_pos s hp).le,ht]
    apply (eq_div_iff (mass_pos (T_arc s) hs).ne').mpr
    linear_combination (T s t)^n * hv
  have hu : UpperSemicontinuous g := usc_gauge hm h h0 z
  obtain ⟨hi,hg⟩ := PR.layer_mass hm hu.measurable (fun x => (bounds hm s K z x).1)
    (fun x => (bounds hm s K z x).2) (fun t hp => by
      rw [he t hp];exact shell_compact h z _) hv' hm'
  have hl : Law s g := ⟨fun x => (bounds hm s K z x).1,hi,hg,hu,
    PR.shape_of_cost (cost hm h h0)⟩
  have hM : M g = m := (peak_gauge hm s h h0 z).2
  have hvf : ProfileOf g (T s) := by
    intro t hp
    rw [level,hM,← ht]
    exact hv' t hp
  exact ⟨hl,hM,(moments hl hn hs hvf).1.trans (ref_avg hs)⟩

theorem gauges (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m) :
    Law s g ∧ M g = m ∧ mean g = Center.mu n s ↔
      ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ m * volume.real K * moment n (T s) 0 = 1 ∧
        g = gauge s m K z := by
  constructor
  · rintro ⟨hg,he,hw⟩
    obtain ⟨w,hx⟩ := hg.attained
    have hl := linear_model hg (hg.linear_of_mean hn hs hw hx)
    have hv := (model_volume hg (T_arc s) hl).2
    obtain ⟨z,K,hK,h0,h⟩ := hl
    have hh := hv K z hK h
    rw [he] at hh
    refine ⟨z,K,hK,h0,hh,level_ext hm (fun x =>
      ⟨hg.nonneg x,(hg.M_eq.2 x).trans_eq he⟩) (bounds hm s K z) ?_⟩
    intro t ht x
    rw [level_gauge hm hK h0 ht,← he]
    change x ∈ level g t ↔ x ∈ shell K z (T s t)
    rw [h t ht]
    rfl
  · rintro ⟨z,K,hK,h0,hv,rfl⟩
    exact gauge_law hn hs hm hK h0 hv z

theorem same_lift (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : mean g = Center.mu n s) (ht : 0 < t) :
    p (sampling g) (information g) t = p (Center.cube n) (Center.W n s) t := by
  obtain ⟨z,hz⟩ := hg.attained
  have hp := (model_volume hg (T_arc s)
    (linear_model hg (hg.linear_of_mean hn hs he hz))).1
  rw [reference_density hs ht,p,tilt_info hg,hp t ht]
  congr 1
  apply (div_eq_iff (mass_pos (T_arc s) hs).ne').mpr
  rw [mul_right_comm,ref_mass hs,one_mul]

end Planar.TD
