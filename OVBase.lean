import ORRealized
import ORCollapse
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}


def radial (A B C : Set (Space n)) (d : ℝ) (ω : Dir n) :=
  (reach B ω.1-reach A ω.1)/(d*reach C ω.1)
def discrepancy (A B C : Set (Space n)) (d : ℝ) (F : Dir n → ℝ) (ω : Dir n) :=
  |radial A B C d ω-F ω|^2
def radialError (A B C : Set (Space n)) (d : ℝ) (F : Dir n → ℝ) :=
  ∫ ω, discrepancy A B C d F ω ∂σ n
def budget (A B C : Set (Space n)) :=
  ∫ ω : Dir n, OP.loss A B C ω.1 ∂σ n

theorem radial_integrable (h : Pair A B C) (d : ℝ) (hf : MemLp F 2 (σ n)) :
    Integrable (discrepancy A B C d F) (σ n) := by
  have hr {K : Set (Space n)} (hk : PR.Solid K) (hz : 0∈interior K) :
      Continuous (fun ω : Dir n => reach K ω.1) :=
    ((continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp hz)).comp
      continuous_subtype_val).inv₀ fun ω => (gauge_good hk hz (dir_nz ω)).ne'
  have hc : Continuous (radial A B C d) := by
    unfold radial
    simp only [div_mul_eq_div_div]
    exact (((hr h.b h.b0).sub (hr h.a h.a0)).div_const d).div
      (hr h.c h.c0) (fun ω => (ray h.c h.c0 (dir_nz ω)).1.ne')
  have hm : MemLp (radial A B C d) 2 (σ n) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [discrepancy,Pi.sub_apply,Real.norm_eq_abs] using
    (memLp_two_iff_integrable_sq_norm (hm.sub hf).1).mp (hm.sub hf)

theorem radial_gap (h : Pair A B C) (hd : 0<d) {p : Dual n} (ht : Touch C ω.1 p) :
    |(supVal B p-supVal A p)/d-radial A B C d ω|≤OP.loss A B C ω.1/d := by
  have hc := (ray h.c h.c0 ht.nz).1
  have he := sup_midpoint h.a h.b h.c h.mid p
  rw [ht.support] at he
  obtain ⟨_,h₁,h₂,h₃⟩ := ray_compare h ht
  rw [radial,show (supVal B p-supVal A p)/d =
    ((supVal B p-supVal A p)*reach C ω.1)/(d*reach C ω.1) by field_simp;ring,
    ← sub_div,abs_div,abs_of_pos (mul_pos hd hc),
    div_le_div_iff₀ (mul_pos hd hc) hd]
  rw [show OP.loss A B C ω.1*(d*reach C ω.1)=OP.loss A B C ω.1*reach C ω.1*d by ring]
  apply mul_le_mul_of_nonneg_right _ hd.le
  rw [abs_le]
  have hw := congrArg (· * reach C ω.1) he
  dsimp only at hw
  constructor <;> linarith only [h₁,h₂,h₃,hw]

variable [Nontrivial (Space n)]

theorem small (hk : PR.Solid K) (hz : 0∈interior K)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hU : Near K U) (hV : Near K V) (hL : Near K L) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ᵐ ω : Dir n ∂σ n, OP.loss (U j) (V j) (L j) ω.1 ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have hh : ∀ j, Pair ((U ∘ l) j) ((V ∘ l) j) ((L ∘ l) j) :=
    fun j => hN (l j) (Nat.le_add_left _ _)
  unfold Near at hU hV hL
  obtain ⟨M,hM⟩ := eventually_atTop.mp (loss_small hk hz hh (hU.comp hm.tendsto_atTop)
    (hV.comp hm.tendsto_atTop) (hL.comp hm.tendsto_atTop) he)
  refine eventually_atTop.mpr ⟨M+N,fun j hj => ?_⟩
  have h := hM (j-N) (by omega)
  simpa only [Function.comp_apply,l,Nat.sub_add_cancel (show N≤j by omega)] using h

end Planar.OV
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}

theorem square_comparison {x y z l : ℝ} (hd : 0<d)
    (hx : |x-y|≤l/d) (hy : l≤ε) :
    d^2*|x-z|^2 ≤ 2*d^2*|y-z|^2+2*ε*l := by
  have h₁ := (le_div_iff₀ hd).mp hx
  have hl := (mul_nonneg (abs_nonneg _) hd.le).trans h₁
  have h₂ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hd.le) h₁ 2
  rw [mul_pow,sq_abs] at h₂
  rw [sq_abs,sq_abs]
  linarith only [h₂,mul_le_mul_of_nonneg_right hy hl,mul_nonneg (sq_nonneg d) (sq_nonneg (x-2*y+z))]

variable [Nontrivial (Space n)]

theorem compare (h : Pair A B C) (hd : 0<d) (hf : MemLp F 2 (σ n))
    (hl : ∀ᵐ ω : Dir n ∂σ n, OP.loss A B C ω.1≤ε) :
    d^2*error 2 C A B 0 d F ≤ 2*d^2*radialError A B C d F+2*ε*budget A B C ∧
    d^2*radialError A B C d F ≤ 2*d^2*error 2 C A B 0 d F+2*ε*budget A B C := by
  have hi := integrable_loss h.a h.b h.c h.c0 (good_two hf) d
  have hj := radial_integrable h d hf
  have hm := sphere_loss h
  have aux {p q : Dir n → ℝ} (h₁ : Integrable p (σ n)) (h₂ : Integrable q (σ n))
      (hw : ∀ᵐ ω ∂σ n, d^2*p ω≤2*d^2*q ω+2*ε*OP.loss A B C ω.1) :
      d^2*(∫ ω, p ω ∂σ n) ≤ 2*d^2*(∫ ω, q ω ∂σ n)+2*ε*budget A B C := by
    rw [budget,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (h₂.const_mul _) (hm.const_mul _)]
    exact integral_mono_ae (h₁.const_mul _) ((h₂.const_mul _).add (hm.const_mul _)) hw
  refine ⟨aux hi hj ?_,aux hj hi ?_⟩
  · filter_upwards [sphere_touch h.c h.c0,hl] with ω hx hy
    exact square_comparison (z:=F ω) hd (radial_gap h hd hx) hy
  filter_upwards [sphere_touch h.c h.c0,hl] with ω hx hy
  have hw := radial_gap h hd hx
  rw [abs_sub_comm] at hw
  exact square_comparison (z:=F ω) hd hw hy

end Planar.OV
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}

variable [Nontrivial (Space n)]
theorem support_bound (hn : 0<n) (h : Pair A B C)
    {r R D : ℝ} (hr : 0<r) (ha : closedBall 0 r ⊆ A) (hb : closedBall 0 r ⊆ B)
    (hc : closedBall 0 r ⊆ C) (hR : 0<R) (hR' : C ⊆ closedBall 0 R)
    (ha' : volume.real A=1) (hb' : volume.real B=1)
    (hd : volume.real C-1 ≤ D*(d/2)^2) (hp : 0<d) (hf : Good 2 F)
    :
    (∫ ω : Dir n, OP.loss A B C ω.1 ∂σ n) ≤
      ((2*n*D+R^n*(2*penalty n)*(2*(error 2 C A B 0 d F+∫ ω, F ω^2 ∂σ n)))/r^n)*(d/2)^2 := by
  have h₁ := integrable_loss h.a h.b h.c h.c0 hf d
  have h₂ := sq_int hf
  let G := fun ω => (d/2)^2 * 2 * (OQ.loss 2 C A B 0 d F ω + F ω^2)
  have hi : Integrable G (σ n) := (h₁.add h₂).const_mul _
  refine loss_global hn h hr ha hb hc hR hR' ha'.ge hb'.ge hd hi ?_ ?_
  · filter_upwards [sphere_touch h.c h.c0] with ω hω
    let g := (supVal B (nu C 0 ω)-supVal A (nu C 0 ω))/d
    have hh := sup_midpoint h.a h.b h.c h.mid (nu C 0 ω)
    rw [hω.support] at hh
    have hu : supVal A (nu C 0 ω)-1 = -(d/2)*g := by
      unfold g
      field_simp
      linarith only [congrArg (fun y : ℝ => y*d) hh]
    rw [hu,mul_pow,neg_sq]
    change (d/2)^2*g^2≤(d/2)^2*2*(|g-F ω|^2+F ω^2)
    rw [sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (g-2*F ω)]) (sq_nonneg _)
  unfold G
  rw [integral_const_mul,integral_add h₁ h₂,mul_comm (2*(_+_)) ((d/2)^2),mul_assoc]
  exact le_rfl


end Planar.OV
