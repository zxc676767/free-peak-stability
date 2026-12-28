import OVStrong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}


private theorem link_scalar {x y u v t : ℝ} (hr : 0<r) (hu : r≤u) (hR : u≤R)
    (hw : |v/u-1|≤ε) (he : y=u*x+(u-v)*t) :
    y^2 ≤ 2*R^2*x^2+2*R^2*ε^2*t^2 ∧ x^2 ≤ 2/r^2*y^2+2*ε^2*t^2 := by
  have hp := hr.trans_le hu
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at h₁
  have h₂ : y=u*(x-(v/u-1)*t) := by rw [he];field_simp;ring
  have h₃ : x=y/u+(v/u-1)*t := by rw [he];field_simp;ring
  constructor
  · rw [h₂,mul_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hR 2) (sq_nonneg _)).trans ?_
    rw [show 2*R^2*x^2+2*R^2*ε^2*t^2=R^2*(2*x^2+2*ε^2*t^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [sq_nonneg (x+(v/u-1)*t),mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  rw [h₃]
  have hq : (y/u)^2≤(1/r^2)*y^2 := by
    rw [div_pow,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg y) (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le hu 2)
  rw [show 2/r^2=2*(1/r^2) by ring]
  linarith only [sq_nonneg (y/u-(v/u-1)*t),mul_le_mul_of_nonneg_right h₁ (sq_nonneg t),hq]

private theorem link_transfer {X Y : ℕ → ℝ} {a b : ℝ}
    (hn : ∀ j, 0≤Y j)
    (h : ∀ ε>0, ∀ᶠ j in atTop, Y j≤a*X j+b*ε^2)
    (ht : Tendsto X atTop (𝓝 0)) : Tendsto Y atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have hc : Continuous (fun ε : ℝ => b*ε^2) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), b*ε^2<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := (ht.const_mul a).add_const (b*ε^2)
  rw [mul_zero,zero_add] at h₂
  filter_upwards [h ε hε,h₂.eventually_lt_const hε'] with j hj hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn j)]
  exact hj.trans_lt hh

private theorem link_integrals {x y : Dir n → ℝ} {a b : ℝ}
    (hx : MemLp x 2 (σ n)) (hf : MemLp F 2 (σ n))
    (h : ∀ᵐ ω ∂σ n, (y ω)^2≤a*(x ω)^2+b*ε^2*(F ω)^2) :
    (∫ ω, y ω^2 ∂σ n)≤a*(∫ ω, x ω^2 ∂σ n) + (b*(∫ ω, F ω^2 ∂σ n))*ε^2 := by
  have hi := sq_int (good_two hx)
  have hj := sq_int (good_two hf)
  rw [mul_right_comm b,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.const_mul _).add (hj.const_mul _)) h

private theorem rho_cont (h : PR.Solid K) (h₀ : 0∈interior K) :
    Continuous (fun ω : Dir n => reach K ω.1) :=
  ((continuous_gauge h.convex (mem_interior_iff_mem_nhds.mp h₀)).comp
    continuous_subtype_val).inv₀ fun ω => (gauge_good h h₀ (dir_nz ω)).ne'

private theorem link_bounds (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hb : PR.Solid B) (hb₀ : 0∈interior B)
    (hc : PR.Solid C) (hc₀ : 0∈interior C)
    (hk : PR.Solid K) (hk₀ : 0∈interior K)
    (hf : MemLp F 2 (σ n)) (d : ℝ)
    (hr : 0<r) (hi : closedBall 0 r⊆C) (ho : C⊆closedBall 0 R)
    (hw : ∀ᵐ ω : Dir n ∂σ n, |OR.weight K C ω.1-1|≤ε) :
    let Y := ∫ ω : Dir n, ((reach B ω.1-reach A ω.1)/d - reach K ω.1 * F ω)^2 ∂σ n
    let X := radialError A B C d F
    let J := ∫ ω, F ω^2 ∂σ n
    Y≤2*R^2*X+(2*R^2*J)*ε^2 ∧ X≤2/r^2*Y+(2*J)*ε^2 := by
  let x := fun ω => radial A B C d ω - F ω
  let y := fun ω : Dir n => (reach B ω.1-reach A ω.1)/d - reach K ω.1 * F ω
  have hd := ((rho_cont hb hb₀).sub (rho_cont ha ha₀)).div_const d
  have hd' : Continuous (radial A B C d) := by
    unfold radial
    simp only [div_mul_eq_div_div]
    exact hd.div (rho_cont hc hc₀) fun ω => (ray hc hc₀ (dir_nz ω)).1.ne'
  have hx : MemLp x 2 (σ n) :=
    (hd'.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub hf
  have hρ : MemLp (fun ω : Dir n => reach K ω.1) ∞ (σ n) :=
    (rho_cont hk hk₀).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfy : MemLp (fun ω : Dir n => reach K ω.1*F ω) 2 (σ n) := hf.mul' hρ
  have hy : MemLp y 2 (σ n) :=
    (hd.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub hfy
  have h : ∀ᵐ ω ∂σ n, (y ω)^2 ≤ 2*R^2*(x ω)^2+2*R^2*ε^2*(F ω)^2 ∧
      (x ω)^2≤2/r^2*(y ω)^2+2*ε^2*(F ω)^2 := by
    filter_upwards [hw] with ω hω
    have hl := sphere_lower hc hc₀ hr hi ω
    have hu : reach C ω.1≤R := by
      simpa only [div_one] using reach_bound hc hc₀ ho zero_lt_one
        (show 1≤‖ω.1‖ by rw [norm_eq_of_mem_sphere])
    apply link_scalar (v:=reach K ω.1) hr hl hu
    · simpa only [OR.weight,reach,inv_div_inv] using hω
    have hz := (hr.trans_le hl).ne'
    unfold y x radial
    rw [div_mul_eq_div_div,mul_sub,mul_div_cancel₀ _ hz]
    ring
  simp only [radialError,discrepancy,sq_abs]
  exact ⟨link_integrals hx hf (h.mono fun _ hh => hh.1),
    link_integrals hy hf (h.mono fun _ hh => hh.2)⟩


/-- Passing between the normalized and unnormalized radial velocities
uses only convergence of the bodies. No rate relative to δ is needed. -/
theorem link [Nontrivial (Space n)] (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) (hl : ∀ j, PR.Solid (L j))
    (hU : Near K U) (hV : Near K V) (hL : Near K L)
    (hf : MemLp F 2 (σ n)) (δ : ℕ → ℝ) :
    Tendsto (fun j => radialError (U j) (V j) (L j) (δ j) F) atTop (𝓝 0) ↔
    Tendsto (fun j => ∫ ω : Dir n, ((reach (V j) ω.1-reach (U j) ω.1)/δ j -
      reach K ω.1 * F ω)^2 ∂σ n) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  obtain ⟨B,hB⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := |B|+1
  have center {S : ℕ → Set (Space n)} (h : ∀ j, PR.Solid (S j)) (h' : Near K S) :
      ∀ᶠ j in atTop, (0:Space n)∈interior (S j) :=
    (MD.inside hk.compact hk.nonempty h h' isCompact_singleton (singleton_subset_iff.mpr hz)).mono
      fun _ hj => hj (mem_singleton _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (center hl hL)
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have h₀ : ∀ j, 0∈interior ((L ∘ l) j) := fun j => hN (l j) (Nat.le_add_left _ _)
  have hw (ε : ℝ) (he : 0<ε) : ∀ᶠ j in atTop,
      ∀ᵐ ω : Dir n ∂σ n, |OR.weight K (L j) ω.1-1|≤ε := by
    unfold Near at hL
    obtain ⟨M,hM⟩ := eventually_atTop.mp (weight_close hk hz (fun _ => hk)
      (fun j => hl (l j)) (fun _ => hz) h₀ (constant_near K) (hL.comp hm.tendsto_atTop) he)
    refine eventually_atTop.mpr ⟨M+N,fun j hj => ?_⟩
    have h := hM (j-N) (by omega)
    simpa only [Function.comp_apply,l,Nat.sub_add_cancel (show N≤j by omega)] using h
  let X := fun j => radialError (U j) (V j) (L j) (δ j) F
  let Y := fun j => ∫ ω : Dir n, ((reach (V j) ω.1-reach (U j) ω.1)/δ j -
      reach K ω.1 * F ω)^2 ∂σ n
  let J := ∫ ω, F ω^2 ∂σ n
  have hb (ε : ℝ) (he : 0<ε) : ∀ᶠ j in atTop,
      Y j≤2*R^2*X j+(2*R^2*J)*ε^2 ∧ X j≤2/r^2*Y j+(2*J)*ε^2 := by
    filter_upwards [hw ε he,center hu hU,center hv hV,center hl hL,
      MD.inside hk.compact hk.nonempty hl hL (isCompact_closedBall _ _) hr',
      Tendsto.eventually_lt_const zero_lt_one hL] with j hj h₁ h₂ h₃ hi hdist
    have ho : L j ⊆ closedBall 0 R := by
      intro y hy
      have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hl j).nonempty
        hk.compact.isBounded (hl j).compact.isBounded
      obtain ⟨x,hx,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hdist hh
      rw [mem_closedBall]
      have hq := dist_triangle y x 0
      rw [dist_zero_right x,dist_comm y x] at hq
      exact hq.trans ((add_le_add hxy.le ((hB x hx).trans (le_abs_self _))).trans_eq (add_comm ..))
    exact link_bounds (hu j) h₁ (hv j) h₂ (hl j) h₃ hk hz hf _ hr (hi.trans interior_subset) ho hj
  exact ⟨link_transfer (X:=X) (Y:=Y) (a:=2*R^2) (b:=2*R^2*J)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun ε he => (hb ε he).mono fun _ h => h.1),
    link_transfer (X:=Y) (Y:=X) (a:=2/r^2) (b:=2*J)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun ε he => (hb ε he).mono fun _ h => h.2)⟩

end Planar.OV
