import BAPWindow
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {F : Set (Space n)} {e : NI.Chart n}
  {A K U W : Set (Space (n+1))} {a b c t d s z : ℝ}

open Metric
variable {P : Set (Space (n+1))} {p z₀ : Space (n+1)} {D R : ℕ → ℝ}
  {Z : ℕ → Space (n+1)} {u : ℝ}

/-- Exact pullback of a Minkowski recovery section by the affine chart
of a comparison level. Z is the apex displacement divided by D. -/
def pull (K P : Set (Space (n+1))) (u d r : ℝ) (x : Space (n+1)) :=
  {y | r • y + d • x ∈ u • K + d • P}

def planarZone (e : NI.Chart n) (K : Set (Space (n+1))) :=
  {x | (e x).1 ≤ 0 → x∈K}

theorem in_zone (ha : IsCompact A) (hg : A ⊆ interior (planarZone e K))
    (hD : Tendsto D atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 u)) (hu : 0<u)
    (hZ : Tendsto Z atTop (𝓝 z₀)) (p : Space (n+1)) :
    ∀ᶠ j in atTop, ∀ x∈A, (R j/u) • x+(D j/u) • (Z j-p) ∈ planarZone e K := by
  obtain ⟨a,ha',hi⟩ := ha.exists_cthickening_subset_open isOpen_interior hg
  obtain ⟨M,hM⟩ := ha.exists_bound_of_continuousOn continuous_id.continuousOn
  have h₁ := (((hR.div_const u).sub_const 1).abs.mul_const M).add
    (((hD.div_const u).smul (hZ.sub_const p)).norm)
  rw [div_self hu.ne',sub_self,abs_zero,zero_mul,zero_div,zero_smul,norm_zero,zero_add] at h₁
  filter_upwards [h₁.eventually_lt_const ha'] with j hj
  intro x hx
  apply interior_subset
  apply hi
  refine mem_cthickening_of_dist_le _ _ _ _ hx ?_
  rw [dist_eq_norm,add_sub_right_comm,
    show (R j/u) • x-x=(R j/u-1) • x by rw [sub_smul,one_smul]]
  refine (norm_add_le ..).trans (le_trans ?_ hj.le)
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)) le_rfl

theorem exact_pull (hk : ∀ x∈K, (e x).1≤0)
    (hp : p∈P) (hp' : ∀ x∈P, (e x).1≤(e p).1)
    (hu : 0<u) (hd : 0<d) (hr : 0<t) (x : Space (n+1))
    (hg : (t/u) • x+(d/u) • (z₀-p) ∈ planarZone e K) :
    x∈pull K P u d t z₀ ↔ (e x).1≤d*((e p).1-(e z₀).1)/t := by
  rw [le_div_iff₀ hr]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩
    have hm := congrArg (fun y => (e y).1) he
    simp only [map_smul,map_add,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at hm
    linarith only [hm,mul_nonpos_of_nonneg_of_nonpos hu.le (hk a ha),
      mul_le_mul_of_nonneg_left (hp' b hb) hd.le]
  intro hx
  have hh : (t/u) • x+(d/u) • (z₀-p)∈K := by
    apply hg
    simp only [map_smul,map_add,map_sub,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ hu.le
    linarith only [hx]
  refine ⟨_,⟨_,hh,rfl⟩,_,⟨p,hp,rfl⟩,?_⟩
  change u • ((t/u) • x+(d/u) • (z₀-p))+d • p=t • x+d • z₀
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne',
    smul_sub,add_assoc,sub_add_cancel]

theorem pull_compact (hk : IsCompact K) (hp : IsCompact P)
    (u d : ℝ) (hr : 0<t) (x : Space (n+1)) :
    IsCompact (pull K P u d t x) := by
  let L := u • K + d • P
  have he : pull K P u d t x = (fun y => t⁻¹ • (y-d • x)) '' L := by
    ext y
    constructor
    · intro h
      exact ⟨_,h,by dsimp only;rw [add_sub_cancel_right,inv_smul_smul₀ hr.ne']⟩
    rintro ⟨w,hw,rfl⟩
    change t • (t⁻¹ • (w-d • x))+d • x∈L
    rwa [smul_inv_smul₀ hr.ne',sub_add_cancel]
  rw [he]
  exact ((hk.smul u).add (hp.smul d)).image (by fun_prop)


end Planar.BAP
