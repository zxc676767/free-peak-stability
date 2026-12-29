import Z7PArray
import Z7PFirst
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

variable {b : Vec k}

abbrev blockType (k : ℕ) := ℝ × Vec k
def dens (c γ d : ℝ) (b : Vec k) (z : blockType k) :=
  init c z.1 * (stretch γ d z.1 ^ k)⁻¹ * product b ((stretch γ d z.1)⁻¹ • z.2)
def move (c γ d : ℝ) (b : Vec k) (z : blockType k) : blockType k :=
  (first c z.1,stretch γ d (first c z.1) • JP.array b z.2)

theorem dens_meas (c γ d : ℝ) (b : Vec k) : Measurable (dens c γ d b) := by
  have hs : Measurable (fun z : blockType k => stretch γ d z.1) := (stretch_meas γ d).comp measurable_fst
  exact (((init_meas _).comp measurable_fst).mul ((hs.pow_const k).inv)).mul
    ((product_meas _).comp (hs.inv.smul measurable_snd))

theorem move_meas (c γ d : ℝ) (hb : ∀ i, b i ∈ Ioc (0:ℝ) 1) :
    Measurable (move c γ d b) :=
  ((first_meas c).comp measurable_fst).prodMk
    (((stretch_meas γ d).comp ((first_meas c).comp measurable_fst)).smul
      ((JP.array_meas hb).comp measurable_snd))

theorem scale_lin (b : Vec k) (hx : 0 < x) (f : Vec k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (product b y) * f (x • y)) =
    ENNReal.ofReal ((x^k)⁻¹) * ∫⁻ y, ENNReal.ofReal (product b (x⁻¹ • y)) * f y := by
  have hchange : (volume : Measure (Vec k)).map (fun y => x • y) =
      ENNReal.ofReal ((x^k)⁻¹) • volume := by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs,Measure.addHaar_preimage_smul _ hx.ne',
      Measure.smul_apply,smul_eq_mul]
    simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos hx k))]
  let g := fun y => ENNReal.ofReal (product b (x⁻¹ • y)) * f y
  have hg : Measurable g :=
    ((product_meas _).ennreal_ofReal.comp (by fun_prop)).mul hf
  have h := lintegral_map (μ:=(volume : Measure (Vec k))) hg
    (show Measurable (fun y : Vec k => x • y) by fun_prop)
  rw [hchange,lintegral_smul_measure,smul_eq_mul] at h
  simpa only [g,inv_smul_smul₀ hx.ne'] using h.symm

theorem fiber (hc : c < 1) (hd : 0 ≤ d) (hb : ∀ i, b i ∈ Ioc (0:ℝ) 1)
    {f : blockType k → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (dens c γ d b (x,y)) * f (x,y)) =
      ENNReal.ofReal (init c x) *
        ∫⁻ y, f (x,stretch γ d x • JP.array b y) ∂raw k := by
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · have hp : 0 < stretch γ d x := stretch_pos hd hx.1
    have hm : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    have hh : Measurable (fun y : Vec k => f (x,stretch γ d x • y)) :=
      hm.comp (measurable_const.smul measurable_id)
    rw [← lintegral_map hh (JP.array_meas hb), product_law b hb,
      lintegral_withDensity_eq_lintegral_mul _ (product_meas _).ennreal_ofReal hh]
    simp only [Pi.mul_apply]
    have hqm : Measurable (fun y : Vec k => ENNReal.ofReal (product b ((stretch γ d x)⁻¹ • y))) :=
      (product_meas b).ennreal_ofReal.comp (measurable_const.smul measurable_id)
    rw [scale_lin b hp _ hm,← mul_assoc,← lintegral_const_mul _ (hqm.mul hm)]
    apply lintegral_congr
    intro y
    simp only [dens,Function.comp_apply,ENNReal.ofReal_mul (init_nn hc x),
      ENNReal.ofReal_mul (show 0 ≤ (stretch γ d x ^ k)⁻¹ by positivity),
      ENNReal.ofReal_mul (mul_nonneg (init_nn hc x) (show 0 ≤ (stretch γ d x ^ k)⁻¹ by positivity)),
      mul_assoc]
  simp [dens,init,hx]

theorem push (hc : c < 1) (hd : 0 ≤ d) (hb : ∀ i, b i ∈ Ioc (0:ℝ) 1) :
    (CX.noise.prod (raw k)).map (move c γ d b) =
      volume.withDensity (fun z => ENNReal.ofReal (dens c γ d b z)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm := (dens_meas c γ d b).ennreal_ofReal
  rw [lintegral_map hf (move_meas _ _ _ hb),lintegral_prod (fun z => f (move c γ d b z)) (hf.comp (move_meas c γ d hb)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hf,Measure.volume_eq_prod,
    lintegral_prod ((fun z => ENNReal.ofReal (dens c γ d b z)) * f) (hm.mul hf).aemeasurable]
  simp only [Pi.mul_apply,fiber hc hd hb hf,move]
  let g := fun x => ∫⁻ y, f (x,stretch γ d x • JP.array b y) ∂raw k
  have hg : Measurable g := by
    exact (hf.comp (measurable_fst.prodMk (((stretch_meas γ d).comp measurable_fst).smul
      ((JP.array_meas hb).comp measurable_snd)))).lintegral_prod_right'
  rw [← lintegral_map hg (first_meas c),first_push hc,
    lintegral_withDensity_eq_lintegral_mul _ (init_meas c).ennreal_ofReal hg]
  rfl

end Planar.Z7P
