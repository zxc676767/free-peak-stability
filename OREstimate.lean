import ORExpansion
import ORWeighted
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

variable [Nontrivial (Space n)]
def bill (n : ℕ) (M ε d J e I : ℝ) :=
  n/2 * J + (M*(n/2)/ε)*((∫ _ : Dir n, ε^2 ∂σ n)+e) +
    (M*(penalty n/4)*2*d)*(e+I)

theorem estimate (hn : 0<n) (h : Pair A B C) (hd : 0<d) (he : 0<ε)
    (hf : MemLp F 2 (σ n)) (hm : ∀ ω, power C ω≤M) :
    (volRadius A-volRadius C)/d ≤
      volRadius C * bill n M ε d (average C F) (error 2 C B A 0 d F) (∫ ω, F ω^2 ∂σ n) /
      ((n:ℝ)^2*volume.real C) := by
  let a := (n:ℝ)/2
  let b := penalty n/4
  let H := OQ.loss 2 C B A 0 d F
  obtain ⟨ha,ha'⟩ := power_mass hn h.a h.a0
  obtain ⟨hc,hc'⟩ := power_mass hn h.c h.c0
  have hi : Integrable H (σ n) := integrable_loss h.b h.a h.c h.c0 (good_two hf) d
  have h₁ := power_times h.c h.c0 hf hm
  have h₂ := integrable_const (μ:=σ n) (ε^2)
  have h₃ := sq_int (good_two hf)
  have h₄ : Integrable (fun ω => a*(power C ω*F ω)) (σ n) := h₁.const_mul a
  have h₅ : Integrable (fun ω => (M*a/ε)*(ε^2+H ω)) (σ n) := (h₂.add hi).const_mul _
  have h₆ : Integrable (fun ω => (M*b*2*d)*(H ω+F ω^2)) (σ n) := (hi.add h₃).const_mul _
  have h₇ : Integrable (fun ω => a*(power C ω*F ω)+(M*a/ε)*(ε^2+H ω)) (σ n) := h₄.add h₅
  have hu : (∫ ω, power A ω ∂σ n) ≤
      ∫ ω, power C ω + d*(a*(power C ω*F ω)+(M*a/ε)*(ε^2+H ω)+
        (M*b*2*d)*(H ω+F ω^2)) ∂σ n := by
    apply integral_mono_ae ha (hc.add ((h₇.add h₆).const_mul d))
    filter_upwards [sphere_touch h.c h.c0] with ω hw
    exact expansion (z':=F ω) he hd (pow_nonneg (ray h.c h.c0 hw.nz).1.le n)
      (hm ω) (show 0≤a by unfold a; positivity) (div_nonneg (penalty_nn n) (by norm_num))
      (expansion_ray h hw hd)
  have h₈ : Integrable (fun ω => a*(power C ω*F ω)+(M*a/ε)*(ε^2+H ω)+
        (M*b*2*d)*(H ω+F ω^2)) (σ n) := h₇.add h₆
  rw [ha',integral_add hc (h₈.const_mul d),hc',integral_const_mul,
    integral_add h₇ h₆,integral_add h₄ h₅,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add h₂ hi,integral_add hi h₃] at hu
  change volume.real A*n ≤ volume.real C*n +
    d*bill n M ε d (average C F) (error 2 C B A 0 d F) (∫ ω, F ω^2 ∂σ n) at hu
  have hp := h.c.pos
  rw [div_le_div_iff₀ hd (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (vol_pos h.c).le,
    mul_le_mul_of_nonneg_left (root_growth h.a h.c hn) (Nat.cast_nonneg (α:=ℝ) n)]

omit [Nontrivial (Space n)] in
theorem bill_limit (_hn : 0<n) (M J I : ℝ) :
    Tendsto (fun ε => 1*bill n M ε 0 J 0 I / ((n:ℝ)^2*1))
      (𝓝[>] 0) (𝓝 ((n/2*J)/((n:ℝ)^2))) := by
  have he : Tendsto (fun ε : ℝ => (n/2*J+M*(n/2)*(σ n).real univ*ε)/((n:ℝ)^2))
      (𝓝[>] 0) (𝓝 ((n/2*J)/((n:ℝ)^2))) := by
    simpa only [mul_zero,add_zero] using
      ((show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
        (M*(n/2)*(σ n).real univ) |>.const_add (n/2*J) |>.div_const ((n:ℝ)^2))
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0<ε := hε
  rw [bill,integral_const,smul_eq_mul]
  field_simp
  ring

theorem cap (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K) (hu : volume.real K=1)
    (hc : ∀ j, PR.Solid (L j)) (hL : Near K L)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0)) (hf : MemLp F 2 (σ n))
    (hl : Tendsto (fun j => error 2 (L j) (V j) (U j) 0 (δ j) F) atTop (𝓝 0))
    (ha : (n/2*average K F)/((n:ℝ)^2)<a) :
    ∀ᶠ j in atTop, (volRadius (U j)-volRadius (L j))/δ j<a := by
  have hz' := hp.mono fun _ hj => hj.c0
  obtain ⟨M,hM,hm⟩ := bound_power hk hc hL hz'
  let I := ∫ ω, F ω^2 ∂σ n
  obtain ⟨ε,he,he'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and
    ((bill_limit hn M (average K F) I).eventually_lt_const ha)).exists
  have hv := hL.mass hk hc
  rw [hu] at hv
  have hr : Tendsto (fun j => volRadius (L j)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hv.rpow_const (p:=1/(n:ℝ)) (Or.inl one_ne_zero)
  have hJ := average_limit hk hc hL hz hz' hf
  have hb : Tendsto (fun j => bill n M ε (δ j) (average (L j) F)
      (error 2 (L j) (V j) (U j) 0 (δ j) F) I) atTop
      (𝓝 (bill n M ε 0 (average K F) 0 I)) := by
    unfold bill
    exact ((hJ.const_mul _).add ((hl.const_add _).const_mul _)).add
      ((h₀.const_mul _).mul (hl.add_const _))
  have ht := (hr.mul hb).div (hv.const_mul ((n:ℝ)^2)) (by positivity)
  filter_upwards [hm,hp,ht.eventually_lt_const he'] with j hj hj' hj''
  exact (estimate hn hj' (hd j) he hf hj).trans_lt hj''

end Planar.OR
