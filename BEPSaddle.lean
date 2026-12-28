import BEPScore
import BEPScalar
import BEPSpatial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

/-- The spatial minimization and scalar maximization have a saddle.
The argument also covers a zero optimal value. -/
theorem saddle [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n)) (p : Space n) :
    ∃ c∈Ioo (-1:ℝ) 1, BEO.value s c K F (ICW.contact K p)=IGM.peak s K F p ∧
      ∃ (b : ℝ) (x : Space n), fit s c K F (ICW.contact K p) b x=IGM.peak s K F p ∧
        ∀ t∈Ioo (-1:ℝ) 1, fit s t K F (ICW.contact K p) b x≤IGM.peak s K F p := by
  let C := ICW.contact K p
  have hC : NullMeasurableSet C (σ n) := ICW.contact_meas _ _
  have h₀ : (Ioo (-1:ℝ) 1).Nonempty := ⟨0,neg_one_lt_zero,one_pos⟩
  obtain ⟨c,hc,hm⟩ := maximum hn hs hk hi hf p
  let V := BEO.value s c K F C
  have he (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) :
      (BCM.low univ (game s K F C) V t).Nonempty := by
    obtain ⟨z,hz⟩ := attained hn hs ht hk hi hf hC
    exact ⟨z,mem_univ _,hz.trans_le (hm _ ht)⟩
  obtain ⟨z,_,hz⟩ := BCM.minimax_concave (A:=univ) (f:=game s K F C) (B:=V)
    h₀ (convex_Ioo _ _) (fun _ ht => compact hn hs ht hk hi hf hC V)
    (fun _ ht => (spatial hn hs ht hk hi hf hC).convex_le V) he
    (fun w _ => (path hn hs hk hi hf p w).1)
    (fun w _ => (path hn hs hk hi hf p w).2.1)
  have hp : V=IGM.peak s K F p :=
    le_antisymm (value_le_peak hn hs hc hk hi hf p)
      (peak_le (b:=z.1) (x:=z.2) hn hs hk hi hf hz)
  exact ⟨c,hc,hp,z.1,z.2,(le_antisymm (hz c hc)
    (value_le hn hs hc K F C z.1 z.2)).trans hp,fun t ht => (hz t ht).trans_eq hp⟩

theorem fixed_price [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n)) (p : Space n) :
    ∃ c∈Ioo (-1:ℝ) 1, BEO.value s c K F (ICW.contact K p)=IGM.peak s K F p := by
  obtain ⟨c,hc,he,_⟩ := saddle hn hs hk hi hf p
  exact ⟨c,hc,he⟩

end Planar.BEP
