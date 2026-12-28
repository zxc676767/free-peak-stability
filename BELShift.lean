import BEYBase
import BDWBudget
import ORNear
import LUNear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

theorem segment (hx : PR.Solid X) (hy : PR.Solid Y) (z : Space (m+2)) (ht : t∈Icc (0:ℝ) 1) :
    ON.segment X (NJ.center Y z) t=NJ.center (ON.segment X Y t) (t • z) := by
  apply eq_support (stable hx (center_body hy z) ht) (center_body (stable hx hy ht) _)
  intro l
  rw [OQ.support hx (center_body hy z) ht,center_sup hy,center_sup (stable hx hy ht),
    OQ.support hx hy ht,map_smul,smul_eq_mul]
  ring

theorem path (hx : PR.Solid X) (hy : PR.Solid Y) (z : Space (m+2)) :
    OQ.path X (NJ.center Y z)=OQ.path X Y := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Icc_infinite zero_lt_one).mono fun t ht => ?_
  rw [Set.mem_setOf_eq,OQ.value hx (center_body hy z) ht,OQ.value hx hy ht,segment hx hy z ht,center_vol]

theorem energy (hx : PR.Solid X) (hy : PR.Solid Y) (z : Space (m+2)) :
    Q X X (NJ.center Y z)=Q X X Y := by
  have he : OQ.mid X (NJ.center Y z)=NJ.center (OQ.mid X Y) ((1/2:ℝ) • z) :=
    segment hx hy z (by constructor <;> norm_num)
  rw [Q,Q,OQ.linear,OQ.linear,quadratic,quadratic,path hx hy,he,path hx (middle hx hy)]

theorem value {ι : Type} [Fintype ι] (hy : PR.Solid Y) (z : Space (m+2)) (s : ℝ)
    (l : ι → Dual (m+2)) (h b : ι → ℝ) :
    BCQ.value (BCL.bill s l h (fun i => supVal (NJ.center Y z) (l i)) b)=
      BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b) := by
  have he (c β : ℝ) (x : Space (m+2)) :
      BCL.bill s l h (fun i => supVal (NJ.center Y z) (l i)) b c β x=
        BCL.bill s l h (fun i => supVal Y (l i)) b c β (z+x) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [center_sup hy,map_add,sub_add_eq_sub_sub]
  unfold BCQ.value
  congr 1
  ext a
  constructor
  · rintro ⟨β,x,hx⟩
    exact ⟨β,z+x,fun c hc => (he c β x).symm.trans_le (hx c hc)⟩
  rintro ⟨β,x,hx⟩
  exact ⟨β,-z+x,fun c hc => by rw [he,add_neg_cancel_left];exact hx c hc⟩

theorem centered (h : BEY.Sample s X Y z r) :
    ∃ Y', 0∈Y' ∧ BEY.Sample s X Y' z r := by
  obtain ⟨ι,hι,l,w,b,hx,hz,hy,hf,he,rfl⟩ := h
  obtain ⟨q,hq⟩ := hy.nonempty
  refine ⟨NJ.center Y q,by simpa [NJ.center] using hq,ι,hι,l,w,b,hx,hz,
    center_body hy q,hf,?_,?_⟩
  · rwa [energy hx hy]
  rw [value hy,energy hx hy]

end Planar.BEL
