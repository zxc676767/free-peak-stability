import Z7PShape
import Z7PScore
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

variable {b : Vec k} {w : ℕ → ℝ}

theorem move_cert (hc : c ∈ Ioo (0:ℝ) 1) (hγ : 0 < γ) (hd : 0 ≤ d)
    (hk : (k:ℝ)*γ*d^2 ≤ reserve c) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, b i+γ ≤ 1) (hv : Moments CX.noise (lat c γ d k) v a) :
    JP.Cert ((CX.noise.prod (raw k)).map (move c γ d b))
      (JP.plus (latLaw c γ d k) (JA.center (∑ i, b i)))
      (v+∑ i, b i) (a+2*∑ i, b i) := by
  have hp (i : Fin k) : b i ∈ Ioc (0:ℝ) 1 := ⟨hb i,by linarith [hu i]⟩
  have ha : MeasurePreserving (lat c γ d k) CX.noise (latLaw c γ d k) := ⟨lat_meas _ _ _ _,rfl⟩
  apply JP.of_spec (U:=fun z : blockType k => lat c γ d k z.1 + score b z.2)
  · refine ⟨move_meas _ _ _ hp,hv.prod (score_mom hb),dens c γ d b,
      c+Real.log (1-c)+k*γ*M c d+(∑ i, b i)+lgamma b,
      dens_meas _ _ _ _,dens_nn hc.2 hd hb,shape hc.2 hγ hd hk hb hu,push hc.2 hd hp,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae CX.noise_nonneg,
      Measure.quasiMeasurePreserving_snd.ae (take_pos hb)] with z hz hq
    let x := first c z.1
    have hx := first_mem hc.2 hz
    have hs : 0 < stretch γ d x := stretch_pos hd hx.1
    have hm : move c γ d b z ∈ domain k :=
      ⟨hx,fun i => mul_nonneg hs.le (Real.rpow_nonneg (hq i).le _)⟩
    have hE : E γ d b (move c γ d b z) = score b z.2 + ∑ i, b i := by
      rw [E,score,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change ((stretch γ d x * (JA.take (b i) (z.2 i) ^ b i)) / stretch γ d x)^(b i)⁻¹ =
        (JA.take (b i) (z.2 i) - b i) + b i
      rw [mul_div_cancel_left₀ _ hs.ne', Real.rpow_rpow_inv (hq i).le (hb i).ne',sub_add_cancel]
    refine ⟨(dens_pos hc.2 hd hb _).mpr hm,?_⟩
    rw [dens_log hc.2 hd hb hm,hE]
    simp only [curve,move,first,sub_sub_cancel,Real.log_exp,lat,L,reserve]
    have hcc := sub_pos.mpr hc.2
    field_simp
    ring
  · exact (show MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
      ((latLaw c γ d k).prod (JA.center (∑ i, b i))) _ from
        ⟨measurable_fst.add measurable_snd,rfl⟩).comp (ha.prod (score_mp b hb))

theorem part_cert (hc : c ∈ Ioo (0:ℝ) 1) (hγ : 0 < γ) (hd : 0 ≤ d)
    (hk : (k:ℝ)*γ*d^2 ≤ reserve c) (hw : ∀ i, 0 < w i)
    (hb : ∀ i < k, w i+γ ≤ 1) (hv : Moments CX.noise (lat c γ d k) v a) :
    JP.Cert (part c γ d w k) (centeredLaw c γ d w k)
      (v+budget w k) (a+2*budget w k) := by
  let b := fun i : Fin k => w i
  have he : budget w k = ∑ i, b i := (Fin.sum_univ_eq_sum_range w k).symm
  unfold centeredLaw
  rw [he]
  have hf := move_cert (b:=b) hc hγ hd hk (fun _ => hw _) (fun i => hb _ i.isLt) hv
  refine hf.pull (e:=QP.hd k) ⟨⟨(QP.hd k).measurable,?_⟩,(chart_hd k).vol,(chart_hd k).linear⟩
  have hm := (pre_meas (k+1)).comp (block_meas c γ d hw)
  have hn := (MeasurePreserving.id (μ:=CX.noise)).prod (pre_mp k)
  have eq : QP.hd k ∘ (pre (k+1) ∘ block c γ d w) =
      move c γ d b ∘ Prod.map id (pre k) := by
    ext z
    · rw [Function.comp_apply,hd_apply]
      rfl
    · rw [Function.comp_apply,hd_apply]
      rfl
  rw [part,Measure.map_map (QP.hd k).measurable hm,eq,
    ← Measure.map_map (move_meas _ _ _ (b:=b) (fun i => ⟨hw _,by
      change w i ≤ 1;linarith [hb _ i.isLt]⟩)) hn.measurable, source, hn.map_eq]

end Planar.Z7P
