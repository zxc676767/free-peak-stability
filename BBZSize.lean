import BBZShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

theorem size (hk : PR.Solid K) (hp : PR.Solid P) (hp₀ : 0∈P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hu : 0<u) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ j in atTop, delta (u • K) (u • K+d j • P) ≤ B*d j := by
  obtain ⟨Q,_,hq,he⟩ := OU.positive_polynomial hk hp
  let R := Q.divX
  have hc : Continuous (fun x => R.eval x) := R.continuous
  have ht := (hc.continuousAt (x:=0)).tendsto.comp (show
      Tendsto (fun j => d j/u) atTop (𝓝 0) by simpa using hd'.div_const u)
  refine ⟨u^n*((|R.eval 0|+1)/u),by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const ((le_abs_self _).trans_lt (lt_add_one _))] with j hj
  have h₁ := div_pos (hd j) hu
  have hi : u • K ⊆ u • K+d j • P := fun y hy =>
    ⟨y,hy,0,⟨0,hp₀,smul_zero _⟩,add_zero _⟩
  rw [NA.nested_delta (hk.compact.smul u) ((hk.compact.smul u).add (hp.compact.smul _)) hi,
    NI.smul_volume K hu.le,OU.mixed_volume hk hp hu (hd j),←OU.positive_volume hk hp h₁,
    ←he _ h₁.le,←mul_sub]
  have hh : Q.eval (d j/u)-volume.real K = R.eval (d j/u)*(d j/u) := by
    have h := congrArg (Polynomial.eval (d j/u)) (Polynomial.divX_mul_X_add Q)
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,hq] at h
    exact sub_eq_iff_eq_add.mpr h.symm
  rw [hh,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hj.le h₁.le).trans ?_)
    (pow_pos hu n).le
  exact le_of_eq (by ring)

theorem point_delta (f g : Space n → ℝ) (hu : 0<u) (hy : 0<y) :
    delta K (adjust s f g y)/u =
      delta (T s y • K) (HI.slice g (M f) y)/(u*T s y^n) := by
  have ht := T_pos s hy
  have hx : shell (adjust s f g y) 0 (T s y)=HI.slice g (M f) y := by
    rw [adjust,XU.origin_shell,smul_inv_smul₀ ht.ne']
  have hv := delta_shell K (adjust s f g y) 0 ht
  rw [hx,XU.origin_shell] at hv
  rw [hv]
  field_simp
  ring

end Planar.BBZ

