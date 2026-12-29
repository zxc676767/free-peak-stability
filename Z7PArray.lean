import Z7PBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

def product {k : ℕ} (b : Vec k) (x : Vec k) := ∏ i, JA.aux (b i) (x i)

theorem product_meas (b : Vec k) : Measurable (product b) :=
  Finset.measurable_prod _ fun _ _ => (JA.aux_meas _).comp (measurable_pi_apply _)

theorem product_nn {b : Vec k} (hb : ∀ i, 0 < b i) (x : Vec k) : 0 ≤ product b x :=
  Finset.prod_nonneg fun i _ => JA.aux_nn (hb i) _

theorem pull_density {X Y : Type} [MeasureSpace X] [MeasureSpace Y] {μ : Measure X}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e) {f : Y → ℝ} (hf : Measurable f)
    (h : μ.map e = volume.withDensity (fun y => ENNReal.ofReal (f y))) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (f (e x))) := by
  have eq : μ = (μ.map e).map e.symm := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [eq,h]
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs,withDensity_apply _ (e.symm.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (e.symm.measurable hs),← lintegral_indicator hs]
  rw [← he.lintegral_comp (hf.ennreal_ofReal.indicator (e.symm.measurable hs))]
  simp [indicator]

theorem product_law (b : Vec k) (hb : ∀ i, b i ∈ Ioc (0:ℝ) 1) :
    (raw k).map (JP.array b) = volume.withDensity (fun x => ENNReal.ofReal (product b x)) := by
  induction k with
  | zero =>
    have he : JP.array b = id := funext fun _ => Subsingleton.elim _ _
    rw [he,Measure.map_id]
    simp [product]
    exact Measure.pi_eq fun s hs => by simp [volume_pi,Measure.pi_pi]
  | succ k ih =>
    let b' := fun i : Fin k => b i.succ
    have hb' (i : Fin k) : b' i ∈ Ioc (0:ℝ) 1 := hb _
    let f := fun z : QL.X k => JA.aux (b 0) z.1 * product b' z.2
    have e : product b = f ∘ hd k := by
      funext x
      simp only [product,f,b',Function.comp_apply,hd_apply,Fin.prod_univ_succ]
    rw [e]
    apply pull_density (hd k) (chart_hd k).vol
      (((JA.aux_meas _).comp measurable_fst).mul ((product_meas _).comp measurable_snd))
    have hf : MeasurePreserving (JA.out (b 0)) CX.noise
        (volume.withDensity (fun x => ENNReal.ofReal (JA.aux (b 0) x))) := by
      have h := JA.take_mp (hb 0).1
      refine ⟨(JA.spec (hb 0).1 (hb 0).2).meas,?_⟩
      change CX.noise.map ((fun x : ℝ => x^(b 0)) ∘ JA.take (b 0)) = _
      rw [← Measure.map_map (by fun_prop) h.measurable,h.map_eq,JA.map_power (hb 0).1]
    have hg : MeasurePreserving (JP.array b') (raw k) _ := ⟨JP.array_meas hb',ih b' hb'⟩
    have he : hd k ∘ JP.array b = Prod.map (JA.out (b 0)) (JP.array b') ∘ hd k := by
      funext z
      simp only [Function.comp_apply,hd_apply]
      rfl
    rw [Measure.map_map (hd k).measurable (JP.array_meas hb),he,
      ((hf.prod hg).comp (chart_hd k).source).map_eq,
      prod_withDensity (JA.aux_meas _).ennreal_ofReal (product_meas _).ennreal_ofReal]
    congr 1
    ext z
    change _ = ENNReal.ofReal (JA.aux (b 0) z.1 * product b' z.2)
    rw [ENNReal.ofReal_mul (JA.aux_nn (hb 0).1 _)]

end Planar.Z7P
