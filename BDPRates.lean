import BCWDistance
import BAQGlobal
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDP
open Dimension NP BCW BCQ
variable {j : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (j+2)} {h m : ι → ℝ}
    {X Y : Set (Space (j+2))} {u : Space (j+2)} {s z : ℝ}

/-- The index convention is that of IGH.lower, so the ambient dimension is j+2. -/
def rates (j : ℕ) (s : ℝ) : Set ℝ :=
  {z | ∃ (ι : Type) (_ : Fintype ι) (X Y : Set (Space (j+2))) (u : Space (j+2))
      (l : ι → Dual (j+2)) (h m : ι → ℝ),
    PR.Solid X ∧ u∈X ∧ PR.Solid Y ∧ Facets (NJ.center X u) l h m ∧ 0<OQ.Q X X Y ∧
    z=value (BCL.bill s l h (fun i => supVal Y (l i)) m)/(2*volume.real X)/
      Real.sqrt (OQ.Q X X Y)}

def C (j : ℕ) (s : ℝ) := sSup (insert 0 (rates j s))

theorem mem (s : ℝ) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : 0<OQ.Q X X Y) :
    value (BCL.bill s l h (fun i => supVal Y (l i)) m)/(2*volume.real X)/
      Real.sqrt (OQ.Q X X Y) ∈ rates j s :=
  ⟨ι,inferInstance,X,Y,u,l,h,m,hk,hz,hp,hF,he,rfl⟩

theorem bounded (hs : 0<1+((j+2:ℕ):ℝ)*s) :
    ∀ z ∈ insert 0 (rates j s), z ≤ IGH.lower j s := by
  rintro z (rfl | ⟨ι,I,X,Y,u,l,h,m,hk,hz,hp,hF,he,rfl⟩)
  · exact (BAQ.range hs).1.le
  exact BCW.global hs hk hz hp hF he

theorem nonneg (j : ℕ) (s : ℝ) : 0≤C j s :=
  Real.sSup_nonneg' ⟨0,mem_insert _ _,le_rfl⟩

theorem le_lower (hs : 0<1+((j+2:ℕ):ℝ)*s) : C j s ≤ IGH.lower j s :=
  csSup_le (insert_nonempty ..) (bounded hs)

theorem bounds (hs : 0<1+((j+2:ℕ):ℝ)*s) : 0 ≤ C j s ∧ C j s ≤ IGH.lower j s :=
  ⟨nonneg _ _,le_lower hs⟩

theorem rate_le (hs : 0<1+((j+2:ℕ):ℝ)*s) (hz : z∈rates j s) : z≤C j s :=
  le_csSup ⟨_,bounded hs⟩ (mem_insert_of_mem _ hz)

theorem rate (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : 0<OQ.Q X X Y) :
    value (BCL.bill s l h (fun i => supVal Y (l i)) m)/(2*volume.real X)/
      Real.sqrt (OQ.Q X X Y) ≤ C j s :=
  rate_le hs (mem s hk hz hp hF he)

theorem approach (hz : 0≤z) (h : z<C j s) : ∃ y ∈ rates j s, z<y := by
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup (insert_nonempty ..) h
  rcases hy with rfl|hy
  · exact False.elim (not_le.mpr hy' hz)
  exact ⟨_,hy,hy'⟩

end Planar.BDP
