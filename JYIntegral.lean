import JYLocal
import MTConvert

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

theorem primitive (hf : Law s f) (hn : 0 < n) (hx : x ∈ BP.interval s) :
    IntegrableOn (slopeN n (radius s f)) (Ioc 0 x) ∧
    (∫ t in Ioc 0 x, slopeN n (radius s f) t) = radius s f x ^ n - radius s f 0 ^ n := by
  let R := radius s f
  have hr := MT.law_adm hf hn
  have hp := hx.1
  let c := fun i : ℕ => x/((i:ℝ)+1)
  have ha (i) : 0 < c i := div_pos hp (by positivity)
  have hb (i) : c i ≤ x := div_le_self hp.le (by simp)
  have hd := MT.domain s
  have hc (i) : c i ∈ BP.interval s := hd.lower hx (ha i) (hb i)
  have hm : Antitone c := by intro i j hij; unfold c;gcongr
  have ht : Tendsto c atTop (𝓝 0) :=
    (tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (g:=fun i : ℕ => (i:ℝ)+1)
      (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop x
  have he := fun i => local_power (n:=n) hr (ha i) hx (hb i)
  have hi : IntegrableOn (slopeN n R) (Ioc 0 x) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I:=R x ^ n)
      (fun i => (he i).1) ht
    filter_upwards with i
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc ?_))
      ((he i).2.trans_le (sub_le_self _ (pow_nonneg (hr.nn _ (hc i)) _)))
    intro t hh
    exact Real.norm_of_nonneg (slopeN_nn hr (hd.lower hx ((ha i).trans hh.1) hh.2))
  have hu : (⋃ i, Ioc (c i) x) = Ioc 0 x := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hh⟩
      exact ⟨(ha i).trans hh.1,hh.2⟩
    intro hh
    obtain ⟨i,h'⟩ := (ht.eventually (gt_mem_nhds hh.1)).exists
    exact ⟨i,h',hh.2⟩
  have hm' : Monotone (fun i => Ioc (c i) x) :=
    fun _ _ hij => Ioc_subset_Ioc (hm hij) le_rfl
  have hl := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm' (f:=slopeN n R)
    (by rwa [hu] : IntegrableOn (slopeN n R) (⋃ i, Ioc (c i) x) volume)
  rw [hu] at hl
  exact ⟨hi,tendsto_nhds_unique hl
    ((tendsto_const_nhds.sub (limit_peak hf hn hc hm ht)).congr fun i => (he i).2.symm)⟩

end Planar.JY
