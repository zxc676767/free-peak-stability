import IACSpatial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

variable {R : ℝ} {g : Space n → ℝ}

theorem spatial_near (hk : PR.Solid K) (hs : ∀ j, PR.Solid (S j))
    (hz : ∀ j, 0∈interior (S j)) (hS : Near K S) (hd : ∀ j, 0<d j)
    (ht : Tendsto d atTop (𝓝 0)) (ha : 0<A) (hsmall : ∀ j, d j*A<1/2)
    (hR : 0<R) (hsub : ∀ j, S j ⊆ closedBall 0 (R/3))
    (hn : ∀ p, D p≤0) (hg : ∀ y, 0≤g y)
    (hb : ∀ j, ∀ p∈bodyPolar (S j), ∀ y∈closedBall 0 R, |D p*g (y-Z j)|≤A) :
    Near K (fun j => spatial (S j) (Z j) (d j) D g) := by
  have hl (j) : 0<1-d j*A := by linarith only [hsmall j]
  have hu (j) : 0<1+2*(d j*A) := by have := hd j; positivity
  have hl' : Tendsto (fun j => 1-d j*A) atTop (𝓝 1) := by
    simpa using (ht.mul_const A).const_sub 1
  have hu' : Tendsto (fun j => 1+2*(d j*A)) atTop (𝓝 1) := by
    simpa using ((ht.mul_const A).const_mul 2).const_add 1
  have hl'' := QB.shell_near hk hS hs hl hl' (tendsto_const_nhds (x:=(0:Space n)))
  have hu'' := QB.shell_near hk hS hs hu hu' (tendsto_const_nhds (x:=(0:Space n)))
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) hl'',
    Tendsto.eventually_lt_const (half_pos he) hu''] with j hj hj'
  have hnd (r : ℝ) (hr : 0<r) :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty
      (QB.shell_body (hs j) hr 0).nonempty hk.compact.isBounded
      (QB.shell_body (hs j) hr 0).compact.isBounded
  obtain ⟨h₁,h₂⟩ := spatial_sandwich (hs j) (hz j) (hd j) ha (hsmall j)
    hR (hsub j) hn hg (hb j)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_) (half_lt_self he)
  · intro y hy
    obtain ⟨z,hz',hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hj (hnd _ (hl j))
    obtain ⟨w,hw,rfl⟩ := hz'
    exact ⟨_,h₁ ⟨w,hw,(zero_add _).symm⟩,hxz.le⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := h₂ hy
  obtain ⟨z,hz',hxz⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (show _∈shell (S j) 0 (1+2*(d j*A)) from ⟨w,hw,zero_add _⟩) hj' (hnd _ (hu j))
  exact ⟨_,hz',by rw [dist_comm]; exact hxz.le⟩

/-- The limiting shift of the support bound on each ray. -/
def spatial_field (K : Set (Space n)) (x : Space n) (D : Dual n → ℝ)
    (g : Space n → ℝ) (ω : Dir n) :=
  D (nu K 0 ω)*g (radial K ω • ω.1-x)

theorem spatial_trace [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D) (hgc : Continuous g) :
    LY.TraceLimit (prof hk hi) (fun j p y => D p*g (y-Z j)) (spatial_field K x D g) := by
  refine Eventually.of_forall fun ω p y hp hy => ?_
  have hl := ((hc.tendsto _).comp hp).mul ((hgc.tendsto _).comp (hy.sub hZ))
  have he : (prof hk hi).r ω=radial K ω := by
    change (gauge (center K 0) ω.1)⁻¹=_
    rw [OP.center_id]
    rfl
  rw [he] at hl
  rw [spatial_field,nu,dif_pos (And.intro hk hi)]
  exact hl

theorem spatial_radial [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j))
    (hh : ∀ j, PR.Solid (H j)) (hw : ∀ j, 0∈interior (H j))
    (hS : Near K S) (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (ha : 0<A) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D) (hgc : Continuous g)
    (hp : ∀ j, LY.Perturb (chart (hs j) (hz j)) (chart (hh j) (hw j))
      A (d j) (fun p y => D p*g (y-Z j))) :
    Tendsto (fun j => ∫ ω, |(radial (H j) ω-radial (S j) ω)/d j-
      radial K ω*spatial_field K x D g ω| ∂σ n) atTop (𝓝 0) := by
  have hG : LD.closeTo (prof hk hi) (fun j => chart (hs j) (hz j)) := by
    rw [LD.closeTo,show (prof hk hi).body=K from OP.center_id K]
    exact hS
  have hl := LY.variation hG ha.le hd ht hp (spatial_trace hk hi hZ hc hgc)
  have he : (prof hk hi).r=radial K := by
    funext ω
    change (gauge (center K 0) ω.1)⁻¹=_
    rw [OP.center_id]
    rfl
  rw [he] at hl
  exact hl

end Planar.IAC
