import ICYBalance
import IACVolume
import IACAligned
import ZTAligned
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}

/-- The zero weighted mean for the aligned trace in arbitrary dimension n≥2. -/
theorem aligned_zero (hn : 1<n) (h : OP.Aligned K A B C δ F) :
    (∫ ω, OP.power K ω * F ω ∂σ n)=0 := by
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (show 2≤n from hn)
  rw [Nat.add_comm] at he
  subst n
  exact ZT.aligned_mean h

theorem residual_mean (hn : 1<n) (h : OP.Aligned K A B C δ F) (b : ℝ) (x : Space n) :
    (∫ ω, YJ.residual K F b x ω ∂σ n) = -(n:ℝ)*b := by
  simp only [YJ.residual,mul_sub]
  rw [integral_sub (QC.rate_int h.body h.center h.square) (QC.move_int h.body h.center b x),
    aligned_zero hn h,YR.affine_mass (by omega) h.body h.center,h.unit]
  ring

theorem mixed_mean (hn : 1<n) (h : OP.Aligned K A B C δ F)
    (hi : Integrable R (σ n)) (k a : ℝ) :
    (∫ ω, OP.power K ω * (k*F ω + a*R ω) ∂σ n) =
    a * ∫ ω, OP.power K ω * R ω ∂σ n := by
  have ht := ICX.mul_continuous hi (ICX.radial_cont h.body h.center)
  simp_rw [mul_add,mul_left_comm (OP.power K _) k,mul_left_comm (OP.power K _) a]
  rw [integral_add ((QC.rate_int h.body h.center h.square).const_mul k) (ht.const_mul a),
    integral_const_mul,integral_const_mul,aligned_zero hn h,mul_zero,zero_add]

/-- The same optimizer works for every affine combination of the trace
and the boundary test. The comparison bodies are only eventually solid. -/
theorem volume_best (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : OP.Aligned K A B C δ F) (hf : ICX.Factored K F) (hp : p∈K) (b : ℝ) (x : Space n) :
    let R := raw K F b x
    ∃ c∈Ioo (-1:ℝ) 1, Integrable (actual K p s c R) (IBF.weight K) ∧
      (∫ ω, actual K p s c R ω ∂IBF.weight K) =
        IDE.value n s (σ n) (supportMask K p) (YJ.residual K F b x) ∧
      Integrable (trial K p s c R) (σ n) ∧ Approximable K p (trial K p s c R) ∧
      (∫ ω, OP.power K ω * trial K p s c R ω ∂σ n) =
        YH.q n s * (∫ ω, YJ.residual K F b x ω ∂σ n) ∧
      ∀ (k a : ℝ) (U : ℕ → Set (Space n)),
        (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j)) →
        Tendsto (fun j => ∫ ω, IAC.price K (C j) (U j) (δ j)
          (fun ω => k*F ω + a*trial K p s c R ω) ω ∂σ n) atTop (𝓝 0) →
        Tendsto (fun j => (volume.real (U j)-volume.real (C j))/δ j) atTop
          (𝓝 (-a*(n:ℝ)*YH.q n s*b)) := by
  obtain ⟨c,hc,ht,he,hi,ha,hm⟩ := balanced_best hn hs h hf hp b x
  refine ⟨c,hc,ht,he,hi,ha,hm,?_⟩
  intro k a U hu hv
  have hI := ((h.square.integrable (by norm_num)).const_mul k).add (hi.const_mul a)
  have hd := IAC.volume_derivative (by omega : 0<n) h.body h.center (IAC.aligned_bodies h)
    h.nearC hu h.pos (F:=fun ω => k*F ω + a*trial K p s c (raw K F b x) ω) hI hv
  rw [mixed_mean hn h hi k a,hm,residual_mean hn h b x] at hd
  rwa [show -a*(n:ℝ)*YH.q n s*b = a*(YH.q n s*(-(n:ℝ)*b)) by ring]

end Planar.ICY
