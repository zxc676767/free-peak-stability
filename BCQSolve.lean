import BCQCore
import BCEResult
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


theorem optimize (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (f : ℝ → ℝ → Space (n+1) → ℝ)
    (he : ∀ c b x, f c b x = game n s k m c (g-shift l h b x))
    (hmn : ∀ c∈Ioo (-1:ℝ) 1, ∃ b x, f c b x=best f c)
    (hlo : ∀ c∈Ioo (-1:ℝ) 1, ∀ b x, best f c ≤ f c b x)
    (hpos : ∀ c∈Ioo (-1:ℝ) 1, ∀ b x, 0 ≤ f c b x) : Solved f := by
  apply solve hn hs hm f he hmn hlo
  refine BCE.maximum hn hs k m (g-shift l h 0 0) (best f)
    (fun c hc => le_ciInf fun b => le_ciInf (hpos c hc b))
    (fun c hc => (hlo c hc 0 0).trans_eq (he c 0 0)) ?_
  intro c hc
  obtain ⟨b,x,hx⟩ := hmn c hc
  exact ⟨_,path hn hs k m (g-shift l h b x),(he c b x).symm.trans hx,
    fun t ht => (hlo t ht b x).trans_eq (he t b x)⟩

theorem ordinary (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) : Solved (plain s l h g m) :=
  optimize (k:=1) hn hs hm _ (plain_game s l h g m)
    (fun _ hc => plain_attained hs hc hm g) (fun _ hc => plain_inf_le hs hc hm g)
    (fun _ hc => plain_nonneg hs hc hm g)

theorem marked (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) : Solved (bill s l h g m) :=
  optimize (k:=h) (l:=l) (h:=h) (g:=g) hn hs hm _
    (fun c b x => bill_cost s l h g m c b x)
    (fun _ hc => bill_attained hn hs hc hm g) (fun _ hc => BCL.inf_le hn hs hc hm g)
    (fun _ hc => BCL.nonneg hn hs hc hm g)

end Planar.BCQ
