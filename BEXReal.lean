import BEXBase
import BCQDual
import BBCPara
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEX
open Dimension ND NI NP NJ OP
variable {n : ℕ} {K Y : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}
  {s c : ℝ} {p : Space (n+2)}

theorem field_bill (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (hy : PR.Solid Y) (s c : ℝ) (p : Space (n+2)) :
    BEO.value s c K (BEO.field K Y) (ICW.contact K p) =
    BCQ.best (BCL.bill s l (fun i => 1-l i p) (fun i => supVal Y (l i)) m) c := by
  have h : BEO.speed K K (Y+K) = BEO.field K Y := by
    ext ω
    simp only [BEO.speed,BEO.field,BBC.sum_read hy hk,add_sub_cancel_right]
  simpa only [h,BBC.sum_read hy hk,add_sub_cancel_right,BCQ.best] using
    BEW.real_bill hk hi hf K (Y+K) s c p

theorem bound (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (hy : PR.Solid Y)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (p : Space (n+2)) :
    BEO.value s c K (BEO.field K Y) (ICW.contact K p) ≤
    BCQ.value (BCL.bill s l (fun i => 1-l i p) (fun i => supVal Y (l i)) m) := by
  have hn : 1<n+1+1 := by omega
  obtain ⟨b,x,hb⟩ := (BCQ.marked hn hs (BCW.weights hf) l (fun i => 1-l i p)
    (fun i => supVal Y (l i))).1.1
  rw [field_bill hk hi hf hy]
  exact (BCL.inf_le hn hs hc (BCW.weights hf) _ b x).trans (hb c hc)

/-- The comparison facets can be chosen independently of the velocity,
the parameter s and the testing height c. -/
theorem test (hk : PR.Solid K) (hi : 0∈interior K) (ht : ON.Polytope K) (p : Space (n+2)) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (n+2)) (h b : ι → ℝ),
      BCW.Facets (NJ.center K p) l h b ∧
      ∀ {Y : Set (Space (n+2))} {s c : ℝ}, PR.Solid Y →
        0<1+((n+2:ℕ):ℝ)*s → c∈Ioo (-1:ℝ) 1 →
        BEO.value s c K (BEO.field K Y) (ICW.contact K p) ≤
          BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b) := by
  obtain ⟨ι,hι,l,m,hf⟩ := facets hk hi ht
  exact ⟨ι,hι,l,_,m,center hf p,fun hy hs hc => bound hk hi hf hy hs hc p⟩

theorem scaled (hk : PR.Solid K) (hi : 0∈interior K) (ht : ON.Polytope K)
    (hy : PR.Solid Y) (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    {D a e : ℝ} (hD : 0<D)
    (ha : a ≤ BEO.value s c K (BEO.field K Y) (ICW.contact K p)/D+e) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (n+2)) (h b : ι → ℝ),
      BCW.Facets (NJ.center K p) l h b ∧
      a ≤ BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b)/D+e := by
  obtain ⟨ι,hι,l,h,b,hf,hb⟩ := test hk hi ht p
  exact ⟨ι,hι,l,h,b,hf,ha.trans (add_le_add
    (div_le_div_of_nonneg_right (hb hy hs hc) hD.le) le_rfl)⟩

end Planar.BEX
