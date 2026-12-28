import BCQCompact
import BCMResult
import BBXMinima
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


set_option maxHeartbeats 800000 in
theorem path (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (k m y : ι → ℝ) :
    ContinuousOn (fun c => game n s k m c y) (Ioo (-1:ℝ) 1) :=
  by
    have hp : ContinuousOn (fun c => price (n+1) s (-c)) (Ioo (-1:ℝ) 1) :=
      (price_cont (by omega) hs).comp continuous_neg.continuousOn fun _ hc => YJ.flip hc
    unfold game cost
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.mul ((continuousOn_const.mul hp).add
      (continuousOn_const.mul (negative_continuous hn hs (k i))))

set_option maxHeartbeats 800000 in
theorem swap (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (f : ℝ → ℝ → Space (n+1) → ℝ)
    (he : ∀ c b x, f c b x = game n s k m c (g-shift l h b x)) :
    B∈BBX.levels (n+1) f ↔ ∀ c∈Ioo (-1:ℝ) 1, ∃ b x, f c b x≤B := by
  constructor
  · rintro ⟨b,x,hb⟩ c hc
    exact ⟨b,x,hb c hc⟩
  intro ht
  have h₀ : (Ioo (-1:ℝ) 1).Nonempty := ⟨0,neg_one_lt_zero,zero_lt_one⟩
  have hh (b x c) : game n s k 1 c (m*(g-shift l h b x))=f c b x := by
    rw [he,game,game,cost_weighted hm]
  have hh' (c) (hc : c∈Ioo (-1:ℝ) 1) :
      (BCM.low (feasible l h g m) (game n s k 1) B c).Nonempty := by
    obtain ⟨b,x,hx⟩ := ht c hc
    exact ⟨_,feasible_iff.mpr ⟨b,x,rfl⟩,(hh b x c).trans_le hx⟩
  obtain ⟨y,hy,hy'⟩ := minimax_concave (A:=feasible l h g m) (f:=game n s k 1) (B:=B) h₀ (convex_Ioo _ _)
    (fun _ hc => compact (k:=k) (l:=l) (h:=h) (g:=g) (m:=m) (B:=B) hn hs hc) (fun _ hc => convex_low (k:=k) (l:=l) (h:=h) (g:=g) (m:=m) (B:=B) hn hs hc) hh'
    (fun y _ => path hn hs k 1 y) (fun y _ => BCT.concave (m:=1) hn hs k (fun _ => zero_le_one) y)
  obtain ⟨b,x,rfl⟩ := feasible_iff.mp hy
  exact ⟨b,x,fun c hc => (hh b x c).symm.trans_le (hy' c hc)⟩

theorem plain_game (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c b x) :
    plain s l h g m c b x = game n s (1:ι→ℝ) m c (g-shift l h b x) := by
  simp only [plain_cost,game,negPrice,Pi.one_apply,one_ne_zero,if_false]

end Planar.BCQ
