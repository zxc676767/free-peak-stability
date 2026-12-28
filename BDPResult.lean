import BDPRates
import BDPZero
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDP
open Dimension NP BCW BCQ
variable {j : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (j+2)} {h m : ι → ℝ}
    {X Y : Set (Space (j+2))} {u : Space (j+2)} {s z : ℝ}

/-- Uniform marked estimate including the zero-energy case. -/
theorem bound (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) :
    value (BCL.bill s l h (fun i => supVal Y (l i)) m) ≤
      2*volume.real X*C j s*Real.sqrt (OQ.Q X X Y) := by
  rcases (OQ.positive hk hk hp).eq_or_lt with he|he
  · rw [zero hs hk hz hp hF he.symm,←he,Real.sqrt_zero,mul_zero]
  have hh := rate hs hk hz hp hF he
  rw [div_le_iff₀ (Real.sqrt_pos.mpr he),div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hk.pos)] at hh
  rwa [mul_assoc (2*volume.real X),mul_comm (2*volume.real X)]

theorem certificate {c : ℝ} {a : ι → ℝ}
    (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : BCL.Certificate s l h m c a) :
    ∑ i, m i*a i*supVal Y (l i) ≤ 2*volume.real X*C j s*Real.sqrt (OQ.Q X X Y) :=
  (BCQ.lower (by omega) hs (weights hF) hc ha (fun i => supVal Y (l i))).trans
    (bound hs hk hz hp hF)

/-- Uniform bound on the marked price for every finite system of facets. -/
def Uniform (j : ℕ) (s A : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {X Y : Set (Space (j+2))} {u : Space (j+2)}
      {l : ι → Dual (j+2)} {h m : ι → ℝ},
    PR.Solid X → u∈X → PR.Solid Y → Facets (NJ.center X u) l h m →
    value (BCL.bill s l h (fun i => supVal Y (l i)) m) ≤
      2*volume.real X*A*Real.sqrt (OQ.Q X X Y)

/-- The constant is the least nonnegative one even when inequalities at
zero quadratic energy are included in the optimization. -/
theorem least (hs : 0<1+((j+2:ℕ):ℝ)*s) :
    IsLeast {A | 0≤A ∧ Uniform j s A} (C j s) := by
  refine ⟨⟨nonneg _ _,?_⟩,?_⟩
  · intro ι I X Y u l h m hk hz hp hF
    exact bound hs hk hz hp hF
  rintro A ⟨hA,ha⟩
  apply csSup_le (insert_nonempty ..)
  rintro _ (rfl|⟨ι,I,X,Y,u,l,h,m,hk,hz,hp,hF,he,rfl⟩)
  · exact hA
  rw [div_le_iff₀ (Real.sqrt_pos.mpr he),div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hk.pos),
    mul_comm _ (2*volume.real X),←mul_assoc]
  exact ha hk hz hp hF

end Planar.BDP
