import QLBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

def raw (k : ℕ) : Measure (X k) := CX.noise.prod (Measure.pi fun _ : Fin k => CX.noise)
def unif (k : ℕ) (x : Fin k → ℝ) := fun i => Real.exp (-x i)
def blockN (k : ℕ) (D : ℝ) (x : X k) := block k D (x.1, unif k x.2)
instance raw_prob (k : ℕ) : IsProbabilityMeasure (raw k) := by unfold raw; infer_instance

theorem unif_cont (k : ℕ) : Continuous (unif k) := by unfold unif;fun_prop
theorem blockN_cont (k : ℕ) (D : ℝ) : Continuous (blockN k D) :=
  (block_cont k D).comp (continuous_fst.prodMk ((unif_cont k).comp continuous_snd))

theorem scale_le (hD : 0 < D) (he : 0 ≤ e) : scale D e ≤ 1 := by
  rw [scale,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))) hD.le

theorem block_mem (hD : 0 < D) (he : 0 ≤ e) {z : Fin k → ℝ} (hz : ∀ i, z i ∈ Icc 0 1) :
    block k D (e,z) ∈ body k D := by
  refine ⟨⟨scale_pos D e,scale_le hD he⟩,?_,fun i => ?_⟩
  · change 0 < weight D (scale D e)
    rw [weight_scale hD]
    exact Real.exp_pos _
  change scale D e * z i ∈ Icc 0 (scale D e)
  exact ⟨mul_nonneg (scale_pos _ _).le (hz i).1,mul_le_of_le_one_right (scale_pos _ _).le (hz i).2⟩

theorem info_block (hD : 0 < D) (he : 0 ≤ e) {z : Fin k → ℝ} (hz : ∀ i, z i ∈ Icc 0 1) :
    -Real.log (density k D (block k D (e,z))) =
      -Real.log (2*D)+(e/2+((k:ℝ)+1)/D*latent e) := by
  rw [density,if_pos (block_mem hD he hz)]
  change -Real.log (2*D*weight D (scale D e)/scale D e^(k+1)) = _
  rw [weight_scale hD,Real.log_div (by positivity) (pow_pos (scale_pos D e) _).ne',
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,scale,Real.log_exp]
  push_cast
  ring

theorem unif_mem {z : Fin k → ℝ} (hz : 0 ≤ z) : ∀ i, unif k z i ∈ Icc 0 1 :=
  fun i => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hz i))⟩

theorem raw_nn (k : ℕ) : ∀ᵐ z ∂raw k, 0 ≤ z := by
  have h : ∀ᵐ z ∂(Measure.pi fun _ : Fin k => CX.noise), 0 ≤ z :=
    ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin k => CX.noise)
      (i:=i)).eventually CX.noise_nonneg)
  exact (Measure.quasiMeasurePreserving_fst.ae CX.noise_nonneg).and
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem density_noise_pos_pt (hD : 0 < D) {z : X k} (hz : 0 ≤ z) :
    0 < density k D (blockN k D z) :=
  (density_pos hD).mpr (block_mem hD hz.1 (unif_mem hz.2))

theorem density_noise_pos (k : ℕ) (hD : 0 < D) :
    ∀ᵐ z ∂raw k, 0 < density k D (blockN k D z) :=
  (raw_nn k).mono fun _ hz => density_noise_pos_pt hD hz

theorem info_noise_pt (hD : 0 < D) {z : X k} (hz : 0 ≤ z) :
    -Real.log (density k D (blockN k D z)) =
      -Real.log (2*D)+(z.1/2+((k:ℝ)+1)/D*latent z.1) :=
  info_block hD hz.1 (unif_mem hz.2)

theorem info_noise (k : ℕ) (hD : 0 < D) :
    ∀ᵐ z ∂raw k, -Real.log (density k D (blockN k D z)) =
      -Real.log (2*D)+(z.1/2+((k:ℝ)+1)/D*latent z.1) :=
  (raw_nn k).mono fun _ hz => info_noise_pt hD hz

end Planar.QL
