import BEGFixed
import BEZGlobal
import BELGood
import BEJShift
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEG
open Dimension ND NP NJ OP OQ BL HG JS LU Ref YR BAR BAG
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K X : Set (Space (m+2))} {J U A B : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

theorem midpoint (hk : PR.Solid K) (hx : PR.Solid X)
    (hu : ∀ j, PR.Solid (A j)) (hv : ∀ j, PR.Solid (B j))
    (ha : Near K A) (hb : Near K B) (hd : Near X (fun j => OP.mid (A j) (B j))) :
    X=K := by
  have ht : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he (X Y : Set (Space (m+2))) : OP.mid X Y = ON.segment X Y (1/2) := by
    simp only [OP.mid,mix,ON.segment,show (1:ℝ)-1/2=1/2 by norm_num]
  have hn := ha.mix hb hk hk hu hv ht
  simp_rw [he] at hd
  have h (j) := stable (hu j) (hv j) ht
  refine OQ.eq_support hx hk fun l => ?_
  have hu' := tendsto_nhds_unique (hd.support_limit hx h (tendsto_const_nhds (x:=l)))
    (hn.support_limit (stable hk hk ht) h tendsto_const_nhds)
  rw [hu',OQ.support hk hk ht]
  ring

theorem anchor {r : ℕ → ℝ} (ha : Tendsto r atTop (𝓝 a)) (hr : a<1)
    (ho : Tendsto O atTop (𝓝 p)) (hw : Tendsto W atTop (𝓝 0)) :
    Tendsto (fun j => IBN.anchor (r j) (O j) (W j) 0) atTop (𝓝 p) := by
  have hh := ((ha.const_sub 1).inv₀ (sub_ne_zero.mpr hr.ne')).smul
    (((ho.add hw).sub_const 0).add (ha.smul ((hw.add_const 0).sub ho)))
  have he : (1-a)⁻¹ • (p+0-0+a • ((0:Space (m+2))+0-p)) = p := by
    simp only [add_zero,sub_zero,zero_sub,smul_neg,←sub_eq_add_neg]
    rw [show p-a • p = (1-a) • p by rw [sub_smul,one_smul],inv_smul_smul₀ (sub_ne_zero.mpr hr.ne')]
  rw [he] at hh
  exact hh

end Planar.BEG
