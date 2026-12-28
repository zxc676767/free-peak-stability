import MESystem
import METriangle
import MTConvert

/-! All ordinary information moments exist. Equality through degree r
is equivalent to equality of the corresponding polynomial tests on
the two radii. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}


open BP Ref Dimension ND CX
variable {f g : Space n → ℝ} {r i : ℕ}

def ordinary (f : Space n → ℝ) (i : ℕ) := raw (sampling f) (information f) i

theorem ordinary_int (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (i : ℕ) :
    Integrable (fun x => information f x ^ i) (sampling f) := by
  obtain ⟨v,hv,hv'⟩ := order_margin hs
  refine ((HR.intY hf hn hs hv).const_mul ((i.factorial:ℝ)/(1-v)^i)).mono'
    (((info_meas hf).pow_const i).aestronglyMeasurable) ?_
  filter_upwards [info_nn hf] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx _)]
  exact exp_control i (sub_pos.mpr hv') hx

theorem law_power (hf : Law s f) (hn : 0 < n) (i : ℕ) :
    raw ((sampling f).prod noise) (Z (information f)) i =
      mom (interval s) n (weight s) (fun t => (time s t)^i) (radius s f) := by
  rw [raw,from_lift hf hn (G:=fun y => y^i) (by fun_prop),mom,
    MT.weighted (fun t => time s t ^ i * radius s f t ^ n)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pR,time_T]
  ring

theorem ordinary_lift (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (i : ℕ) :
    mom (interval s) n (weight s) (fun t => (time s t)^i) (radius s f) =
      (∑ j ∈ Finset.range i, ordinary f j * ((i-j).factorial:ℝ) * (i.choose j:ℝ)) +
        ordinary f i := by
  letI := hf.sampling_prob
  rw [← law_power hf hn i]
  exact (lift_formula (k:=i) (X:=information f) (μ:=sampling f)
    (fun j _ => ordinary_int hf hn hs j)).2

theorem ordinary_iff (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (r : ℕ) :
    (∀ i ≤ r, ordinary f i = ordinary g i) ↔ ∀ i ≤ r,
      mom (interval s) n (weight s) (fun t => (time s t)^i) (radius s f) =
      mom (interval s) n (weight s) (fun t => (time s t)^i) (radius s g) := by
  letI := hf.sampling_prob
  letI := hg.sampling_prob
  have h := raw_iff (k:=r) (X:=information f) (Y:=information g) (μ:=sampling f) (ν:=sampling g)
    (fun i _ => ordinary_int hf hn hs i) (fun i _ => ordinary_int hg hn hs i)
  exact h.trans (forall_congr' fun i => forall_congr' fun _ => by
    rw [law_power hf hn i,law_power hg hn i])

end Planar.MT
