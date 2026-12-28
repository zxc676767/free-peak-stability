import ZZResult
import ZYResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem strict_gap (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hx : ¬∃ x, QC.best Y F=QC.cost Y F 0 x) :
    ∃ r, QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)) < r ∧
      ∀ᶠ j in atTop, r≤FP.dist s (G j)/(l j*d j) := by
  let c := QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0))
  let r := fun j : ℕ => c+1/((j:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 c) := by
    simpa only [r,add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add c)
  by_contra hbad
  have hb (j : ℕ) : ∃ i : ℕ, j ≤ i ∧ FP.dist s (G i)/(l i*d i)<r j := by
    by_contra! h
    exact hbad ⟨r j,lt_add_of_pos_right c (by positivity),eventually_atTop.mpr ⟨j,h⟩⟩
  choose p hp hq using hb
  have hh : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have hn : 0<m+2 := by omega
  have hδ (j) := mul_pos (hl (p j)) (hd (p j))
  apply hx
  apply necessary (G:=G ∘ p) (l:=l ∘ p) hk hz hf (subrecovery hr hh)
    (fun _ => hd _) (hd'.comp hh) (fun _ => hl _) (hl'.comp hh) hs (hh.eventually hG) h₀
  refine XT.converge_of_upper (q:=fun j => r j*(l (p j)*d (p j)))
    hk.pos (FG.J_pos hs) (XT.spread_pos hn hs) hδ ?_ ?_ ?_ ?_
  · filter_upwards [hh.eventually hG] with j hj
    exact (FP.bounds hj.1 hn hs).1
  · intro b hb hb'
    exact hh.eventually (XU.lower hk hz hf hb hb' hr hd hd' hl hl' hs hG)
  · exact Eventually.of_forall fun j => (div_le_iff₀ (hδ j)).mp (hq j).le
  exact ht.congr' (Eventually.of_forall fun j => (mul_div_cancel_right₀ (r j) (hδ j).ne').symm)

theorem even_gap (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    {t : ℝ} (ht : 1<t) (ht' : ∀ᵐ ω ∂σ (m+2), F ω=t ∨ F ω= -1)
    (hK : ∀ y∈Y, -y∈Y) (hF : ∀ᵐ ω ∂σ (m+2), F (-ω)=F ω) :
    ∃ r, QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)) < r ∧
      ∀ᶠ j in atTop, r≤FP.dist s (G j)/(l j*d j) := by
  have hh := ZY.binary (by omega) hk hz hf h₀ ht.le ht' hK hF
  exact strict_gap hk hz hf hr hd hd' hl hl' hs hG h₀ (fun h => ht.ne' (hh.2.2.2.2.mp h))

end Planar.ZZ
