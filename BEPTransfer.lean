import BEPFlow
import BEPField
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

theorem translate (ha : PR.Solid A) (K : Set (Space n)) (C : Set (Dir n))
    (s c b : ℝ) (x p : Space n) :
    fit s c K (BEO.field K (NJ.center A p)) C b x = fit s c K (BEO.field K A) C b (x+p) := by
  apply integral_congr_ae
  filter_upwards with ω
  congr 1
  simp only [YJ.residual,BEO.field,OP.center_sup ha,map_add]
  ring

theorem translate_value (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : PR.Solid A) (K : Set (Space n)) (C : Set (Dir n)) (p : Space n) :
    BEO.value s c K (BEO.field K (NJ.center A p)) C = BEO.value s c K (BEO.field K A) C := by
  apply le_antisymm
  · refine le_ciInf fun b => le_ciInf fun x => ?_
    have h := value_le hn hs hc K (BEO.field K (NJ.center A p)) C b (x-p)
    rwa [translate ha,sub_add_cancel] at h
  refine le_ciInf fun b => le_ciInf fun x => ?_
  rw [translate ha]
  exact value_le hn hs hc _ _ _ _ _

def difference (s c : ℝ) (A : Set (Space n)) (p : Space n) (e : ℝ) (Y : Set (Space n)) :=
  BEO.value s c A (BEO.field A Y) (BDN.artificial A p e) -
  BEO.value s c (BDN.enlarge A p e) (BEO.field (BDN.enlarge A p e) Y)
    (ICW.contact (BDN.enlarge A p e) (BDN.point p e))

theorem transfer [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (h : BDN.Coupled K p S ε) (hy : ∀ j, PR.Solid (Y j)) (hR : ∀ j,Y j⊆closedBall 0 R) :
    Tendsto (fun j => difference s c (S j) p (ε j) (Y j)) atTop (𝓝 0) := by
  have h₁ := (artificial hk hi h).values hn hs hc (tests hk hi h.body h.center h.nearA hy hR)
  have h₂ := (genuine hk hi h).values hn hs hc (tests hk hi h.solid h.origin h.nearP hy hR)
  simpa only [sub_sub_sub_cancel_right,sub_self,difference] using h₁.sub h₂

theorem diameter [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (h : BDN.Coupled K p S ε) (hy : ∀ j, PR.Solid (Y j)) (hR : ∀ j,Metric.diam (Y j)≤R) :
    Tendsto (fun j => difference s c (S j) p (ε j) (Y j)) atTop (𝓝 0) := by
  choose z hz using fun j => (hy j).nonempty
  have hh (j) : NJ.center (Y j) (z j)⊆closedBall 0 R := by
    intro x hx
    have hd := (dist_le_diam_of_mem (hy j).compact.isBounded
      (show z j+x∈Y j from hx) (hz j)).trans (hR j)
    rw [dist_eq_norm,add_sub_cancel_left] at hd
    rwa [mem_closedBall,dist_zero_right]
  refine (transfer hn hs hc hk hi h (fun j => OP.center_body (hy j) (z j)) hh).congr' ?_
  filter_upwards with j
  rw [difference,difference,translate_value hn hs hc (hy j),translate_value hn hs hc (hy j)]

end Planar.BEP
