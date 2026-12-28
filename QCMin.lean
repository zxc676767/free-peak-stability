import QCMotion
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

variable [Nontrivial (Space n)] {p : ℕ → ℕ} {B₀ : ℝ}

def trials (A B : Set (Space n)) (r : ℝ) :=
  {m : ℝ | ∃ (k : ℝ) (z : Space n), 0<k ∧ m=delta A (shell B z k)/r}
def fit (A B : Set (Space n)) (r : ℝ) := sInf (trials A B r)
def values (K : Set (Space n)) (F : Dir n → ℝ) :=
  {m : ℝ | ∃ b x, m=cost K F b x}
def best (K : Set (Space n)) (F : Dir n → ℝ) := sInf (values K F)

omit [Nontrivial (Space n)] in
theorem fit_le {k r : ℝ} (A B : Set (Space n)) (x : Space n) (hr : 0<r) (hk : 0<k) :
    fit A B r ≤ delta A (shell B x k)/r := by
  refine csInf_le ⟨0,?_⟩ ⟨k,x,hk,rfl⟩
  rintro _ ⟨k,z,_,rfl⟩
  exact div_nonneg (delta_nn _ _) hr.le

omit [Nontrivial (Space n)] in
theorem Motion.best_le (h : Motion K S H d F) (b : ℝ) (x : Space n) :
    best K F ≤ cost K F b x := by
  refine csInf_le ⟨0,?_⟩ ⟨b,x,rfl⟩
  rintro _ ⟨b,z,rfl⟩
  exact integral_nonneg fun ω => mul_nonneg (pow_nonneg
    (ray h.body h.interior (dir_nz ω)).1.le _) (abs_nonneg _)

theorem Motion.upper (h : Motion K S H d F) (hb : best K F<B₀) :
    ∀ᶠ j in atTop, fit (S j) (H j) (d j)<B₀ := by
  obtain ⟨_,⟨b,x,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (s:=values K F) ⟨_,0,0,rfl⟩ hb
  let k := fun j => max (1/2) (1+d j*b)
  have hp (j) : 0<k j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht := (h.small.mul_const b).const_add (1:ℝ)
  rw [zero_mul,add_zero] at ht
  have hm : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with j hj
    rw [show k j=1+d j*b from max_eq_right hj.le,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (h.scale j).ne']
  have hx : Tendsto (fun j => (d j)⁻¹ • d j • x) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun j => (inv_smul_smul₀ (h.scale j).ne' x).symm)
  filter_upwards [(h.limit (Z:=fun j => d j • x) hp hm hx).eventually_lt_const hl] with j hj
  exact (fit_le _ _ _ (h.scale j) (hp j)).trans_lt hj
end Planar.QC
