import BEOResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

theorem artificial (hk : PR.Solid K) (hi : 0∈interior K) (h : BDN.Coupled K p S ε) :
    Flow K S (ICW.contact K p) (fun j => BDN.artificial (S j) p (ε j)) := by
  refine ⟨hk,hi,h.body,h.center,h.nearA,ICW.contact_meas K p,
    fun _ => BDN.artificial_meas ..,?_⟩
  filter_upwards [h.marks] with ω hω
  exact hω.mono fun _ hj => hj.1

theorem genuine (hk : PR.Solid K) (hi : 0∈interior K) (h : BDN.Coupled K p S ε) :
    Flow K (fun j => BDN.enlarge (S j) p (ε j)) (ICW.contact K p)
      (fun j => ICW.contact (BDN.enlarge (S j) p (ε j)) (BDN.point p (ε j))) := by
  refine ⟨hk,hi,h.solid,h.origin,h.nearP,ICW.contact_meas K p,
    fun _ => ICW.contact_meas ..,?_⟩
  filter_upwards [h.marks] with ω hω
  exact hω.mono fun _ hj => hj.2

theorem strong (hf : MemLp F 2 (σ n)) (hu : ∀ j, MemLp (U j) 2 (σ n))
    (ht : Tendsto (fun j => ∫ ω, |U j ω-F ω|^2 ∂σ n) atTop (𝓝 0)) :
    Close U (fun _ => F) := by
  refine ⟨fun j => (hu j).integrable (by norm_num),
    fixed (hf.integrable (by norm_num)),?_⟩
  have hl := (ht.const_mul ((σ n).real univ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_) hl
  have hd := (hu j).sub hf
  have hi : Integrable (fun ω => |U j ω-F ω|) (σ n) := (hd.integrable (by norm_num)).abs
  have hs : Integrable (fun ω => ‖U j ω-F ω‖^2) (σ n) :=
    (memLp_two_iff_integrable_sq_norm hd.1).mp hd
  by_cases hz : (σ n).real univ=0
  · have he : σ n = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _))
    simp [he]
  have hp : 0 < (σ n).real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have h := NJ.jensen hp hi (by simpa only [Real.norm_eq_abs,abs_abs] using hs)
  rw [Real.norm_eq_abs,sq_abs] at h
  simp only [Real.norm_eq_abs,abs_abs] at h
  exact Real.le_sqrt_of_sq_le h

end Planar.BEP
