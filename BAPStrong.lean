import YRMass
import ICYVolume
import OWSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open YR OW
variable {n : ℕ} {K : Set (Space n)} {S H J Y : ℕ → Set (Space n)}
  {d a : ℕ → ℝ} {α : ℝ} {F G : Dir n → ℝ} {U V : ℕ → Dir n → ℝ}

theorem mult_rad (g : Strong U F) (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S) :
    Strong (fun j ω => rad (S j) ω * U j ω) (fun ω => rad K ω * F ω) := by
  have hj : ∀ᶠ j in atTop, Continuous (rad (S j)) :=
    (MD.inside hk.compact hk.nonempty hs hS isCompact_singleton (singleton_subset_iff.mpr hz)).mono
      fun j hj => rad_cont (hs j) (hj (mem_singleton 0))
  have hi := rad_cont hk hz
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hi.continuousOn
  refine ⟨(g.seq.and hj).mono fun j h => ICX.mul_continuous h.1 h.2,
    ICX.mul_continuous g.lim hi,?_⟩
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let A := ∫ ω, |F ω| ∂σ n
  have hc : Continuous (fun ε : ℝ => ε*A) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*A<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := (g.error.const_mul (M+ε)).add_const (ε*A)
  rw [mul_zero,zero_add] at h₂
  filter_upwards [g.seq,OT.radial_near hk hz hs hS hε,h₂.eventually_lt_const hε']
    with j h₃ h₄ h₅
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  apply lt_of_le_of_lt _ h₅
  have hu : Integrable (fun ω => (M+ε)*|U j ω-F ω|) (σ n) :=
    (h₃.sub g.lim).abs.const_mul _
  have hv : Integrable (fun ω => ε*|F ω|) (σ n) := g.lim.abs.const_mul _
  unfold A
  rw [←integral_const_mul,←integral_const_mul,←integral_add hu hv]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hu.add hv) ?_
  filter_upwards with ω
  change |rad (S j) ω * U j ω-rad K ω * F ω| ≤ (M+ε)*|U j ω-F ω|+ε*|F ω|
  have hb : |rad K ω|≤M := by simpa using hM ω (mem_univ _)
  have hΔ : |rad (S j) ω-rad K ω|≤ε := h₄ ω
  have hγ : |rad (S j) ω| ≤ M+ε := by
    simpa using (abs_add_le (rad K ω) (rad (S j) ω-rad K ω)).trans (add_le_add hb hΔ)
  rw [show rad (S j) ω * U j ω-rad K ω * F ω =
    rad (S j) ω*(U j ω-F ω)+(rad (S j) ω-rad K ω)*F ω by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hγ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hΔ (abs_nonneg _))

theorem strong_radius [Nontrivial (Space n)] (h : Aligned K S H J d F) :
    Strong (fun j ω => (rad (H j) ω-rad (S j) ω)/(2*d j)) (fun ω => rad K ω * F ω) := by
  have ht := (OV.link h.body h.center h.left h.right (IAC.aligned_bodies h)
    h.nearA h.nearB h.nearC h.square (fun j => 2*d j)).mp (OV.radial_of_aligned h)
  let U := fun j ω => (rad (H j) ω-rad (S j) ω)/(2*d j)
  have hv : ∀ᶠ j in atTop, MemLp (U j) 2 (σ n) := by
    filter_upwards [h.pair] with j hj
    exact (((rad_cont (h.right j) hj.b0).sub (rad_cont (h.left j) hj.a0)).div_const
      _).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : MemLp (fun ω => rad K ω * F ω) 2 (σ n) :=
    h.square.mul' (show MemLp (rad K) ∞ (σ n) from
      (rad_cont h.body h.center).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine ⟨hv.mono (fun j hj => hj.integrable (by norm_num)), hf.integrable (by norm_num), ?_⟩
  have ht' := (ht.const_mul ((σ n).real univ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht'
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ ht'
  filter_upwards [hv] with j hj
  have hd := hj.sub hf
  have hi := (hd.integrable (by norm_num)).abs
  have hs := (memLp_two_iff_integrable_sq_norm hd.1).mp hd
  by_cases hu : (σ n).real univ=0
  · have he : σ n = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top _ _))
    simp [he]
  have hp : 0 < (σ n).real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu)
  have hh := NJ.jensen hp hi (by simpa only [Real.norm_eq_abs,abs_abs] using hs)
  simp only [Real.norm_eq_abs,abs_abs,sq_abs] at hh
  exact Real.le_sqrt_of_sq_le hh

end Planar.BAP
