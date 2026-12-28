import BEMFan
import BEMMixed
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h w μ g : ι → ℝ}

omit [Fintype ι] in
theorem reverse (H : Fan K X l h w) : Fan X K l w h := by
  refine ⟨H.right,H.left,?_,?_,H.nonzero⟩
  · intro a b ha hb hh
    rw [add_comm (a • w), H.combined b a hb ha (by linarith),add_comm (b • K)]
  intro t ht i
  have he : offset w h t=offset h w (1-t) := by rw [offset,offset,sub_sub_cancel,add_comm]
  rw [he]
  exact H.face _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩ i

theorem recover {V : ℕ → ℝ} (h : Tendsto (fun j => (V j-r)/shrink j) atTop (𝓝 s)) :
    Tendsto V atTop (𝓝 r) := by
  have hu := (h.mul shrink_lim).add (tendsto_const_nhds (x:=r))
  rw [mul_zero,zero_add] at hu
  exact hu.congr fun j => by rw [div_mul_cancel₀ _ (shrink_in j).1.ne',sub_add_cancel]

theorem step : Tendsto shrink atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨shrink_lim,Eventually.of_forall fun j => (shrink_in j).1⟩

theorem endpoint (H : Fan K X l h w) (F : ∀ i, NN.Frame (l i)) (hy : PR.Solid Y) :
    lin K Y = ∑ i,(F i).area h * supVal Y (l i) := by
  have ht (i : ι) : Tendsto (fun j => (F i).area (h+shrink j • w)*supVal Y (l i))
      atTop (𝓝 ((F i).area h*supVal Y (l i))) := by
    obtain ⟨_,_,hd,_⟩ := BEG.atom H (by omega) (F i)
    exact (recover (V:=fun j => (F i).area (h+shrink j • w)) (hd.comp step)).mul_const _
  have hu := recover (V:=fun j => lin (K+shrink j • X) Y) (derivative H.left H.right hy)
  exact tendsto_nhds_unique hu ((tendsto_finset_sum Finset.univ fun i _ => ht i).congr
    fun j => (layers H F hy (shrink_in j).1).symm)

end Planar.BEM
