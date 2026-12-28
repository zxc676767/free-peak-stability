import BELPeak
import BELDensity
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

/-- A sequence of genuine laws with the prescribed limiting shape and
mark. For every positive height the volume-normalized levels use the
same translation p and no linear change of coordinates. -/
structure Extremal (s : ℝ) (K : Set (Space (m+2))) (p : Space (m+2))
    (F : ℕ → Space (m+2) → ℝ) : Prop where
  law : ∀ j, Law s (F j)
  positive : ∀ j, 0<V.errorV s (F j)
  approach : Tendsto F atTop (JS.near (m+2) s)
  sharp : Tendsto (fun j => FP.dist s (F j)/Real.sqrt (V.errorV s (F j)))
    atTop (𝓝 (BDP.C m s))
  mode : ∀ j, F j 0=M (F j)
  layers : ∀ y≥0, Near (T s y • NJ.center K p) (fun j => level (F j) y)
  peak : Near {0} (fun j => level (F j) 0)
  base : ∀ y>0, Near K (fun j => LU.normalized (F j) y (ident (m+2)) p)
  marked : ∀ y>0, Near {p} (fun j => peakAt (F j) y p)
  selected : ∀ j y, p∈peakAt (F j) y p

theorem realize (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid K)
    (hv : volume.real K=1) (h : BEY.Shape s K p) :
    ∃ F, Extremal s K p F := by
  obtain ⟨U,Z,F,hU,hZ,ha,hs',hh⟩ := actual hs h
  choose R hR using fun j => (hh j).2.2
  have hu := fun j => (hh j).1
  have hd := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy (y) (hy : 0≤y) : Near (T s y • NJ.center K p) (fun j => level (F j) y) := by
    simpa only [one_mul,one_smul] using scaled_near hk hu hU hZ hR hd hy 1
  have hl (y) (hy : 0<y) (j) : PR.Solid (level (F j) y) := by
    rw [(hR j).layers y hy.le]
    simpa only [one_smul] using ON.solid_mix (center_body (hu j) (Z j)) (hR j).solid
      (T s y) zero_lt_one
  refine ⟨F,fun j => (hR j).law,fun j => (hR j).budget.1,ha,hs',?_,hy,?_,?_,?_,?_⟩
  · intro j
    exact ((hR j).law.M_eq.2 0).antisymm (by simpa [level] using (hR j).summit)
  · simpa only [T_zero,Set.zero_smul_set (center_body hk p).nonempty] using hy 0 le_rfl
  · intro y h₀
    have ht := T_pos s h₀
    apply normalized hk hv (hl y h₀) (inv_pos.mpr ht)
    simpa only [inv_mul_cancel₀ ht.ne',one_smul] using
      scaled_near hk hu hU hZ hR hd h₀.le (T s y)⁻¹
  · intro y h₀
    exact peak_near (solid_scaled (center_body hk p) (T_pos s h₀)) (hy y h₀.le)
      (hl y h₀) (fun j => (hR j).summit) (fun j => (hR j).tiny) hd p
  exact fun j _ => ⟨0,(hR j).summit,by simp⟩

end Planar.BEL
