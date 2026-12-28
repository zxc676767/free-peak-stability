import BATCharge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BAT
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

theorem pull_price (hf : Law s f) (hg : Law s g) (_hy : 0<y) (ht : 0<t)
    (hi : level f y=T s y • K + d • P)
    (hj : HI.slice g (M f) y = BL.shell W (d • x) t) (c : ℝ) :
    let U := pull K P (T s y) d t x
    YM.charged f g d (-c) y = Real.exp (-y)*t^(n+1) *
      ((delta U W+c*(volume.real U-volume.real W))/d) := by
  intro U
  have hh : BL.shell U (d • x) t=level f y := by
    rw [hi]
    ext q
    rw [BL.shell_iff ht]
    change t • (t⁻¹ • (q-d • x)) + d • x∈ T s y • K + d • P ↔ _
    rw [smul_inv_smul₀ ht.ne',sub_add_cancel]
  have hm := hf.M_eq.1
  rw [YM.charged,XU.density,HI.gap_slice hm hf hg,ZZ.signedLoss,
    show HI.slice f (M f) y=level f y from rfl,hj,←hh,
    delta_shell _ _ _ ht,BL.shell_vol _ _ ht.le,BL.shell_vol _ _ ht.le]
  rw [mul_left_comm _ (M f),mul_div_mul_left _ _ hm.ne']
  ring

theorem single (hk : IsCompact K) (hp : IsCompact P) (ha : IsCompact A) (hw : IsCompact W)
    (hf : Law s f) (hg : Law s g) (hy : 0<y) (ht : 0<t) (hd : 0<d) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : level f y=T s y • K + d • P)
    (hj : HI.slice g (M f) y = BL.shell W (d • x) t) :
    (t/T s y)^(n+1) * (w (n+1) s y*tested A (pull K P (T s y) d t x) W c/d)
      ≤ YM.charged f g d (-c) y := by
  let U := pull K P (T s y) d t x
  have hu : IsCompact U := pull_compact hk hp _ _ ht _
  have hn : Pairwise (Disjoint on fun _ : Unit => A) := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  have hh := assembly hu hw hc (fun _ : Unit => ha) hn
  simp only [Fintype.sum_unique] at hh
  have ht' := T_pos s hy
  rw [pull_price hf hg hy ht hi hj c]
  have ht'' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hd.le)
    (show 0≤Real.exp (-y)*t^(n+1) by positivity)
  refine le_trans (le_of_eq ?_) ht''
  unfold w
  unfold U
  field_simp
  ring

end Planar.BAT
