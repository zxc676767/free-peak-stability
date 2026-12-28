import BDSBalance
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Dimension NP Ref XT YH ICZ BCL BCT BCQ
variable {n : ℕ} {s c b : ℝ} {ι : Type*} [Fintype ι]
  {l : ι → Dual (n+1)} {m h r g : ι → ℝ} {x : Space (n+1)}


/-- The one-sided first variations have the same integral at a saddle
point. This applies also to ties on the contact set and zero-area faces. -/
theorem integrals (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1)
    (hx : optimal (bill s l h g m) b x)
    (he : bill s l h g m c b x = value (bill s l h g m)) :
    let r := fun i => g i-l i x-b*h i
    let d := fun i => move (n+1) s c (h i) (r i)
    let P := fun y => w (n+1) s y *
      (∑ i, m i*plus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    let Q := fun y => w (n+1) s y *
      (∑ i, m i*minus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    IntegrableOn P (Ioi (0:ℝ)) ∧ IntegrableOn Q (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), P y) = FG.J (n+1) s 0*value (bill s l h g m)/2 ∧
      (∫ y in Ioi (0:ℝ), Q y) = FG.J (n+1) s 0*value (bill s l h g m)/2 := by
  obtain ⟨⟨hi,hP⟩,⟨hj,hQ⟩⟩ := normalized hn hs hm hc hx he
  have hid : value (bill s l h g m)/2 * FG.J (n+1) s 0 =
      FG.J (n+1) s 0*value (bill s l h g m)/2 := by ring
  exact ⟨hi,hj,hP.trans hid,hQ.trans hid⟩

theorem certificate (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1)
    {v : ι → ℝ} (ha : Certificate s l h m c v)
    (hv : (∑ i, m i*v i*g i)=value (bill s l h g m))
    (hx : optimal (bill s l h g m) b x) :
    let r := fun i => g i-l i x-b*h i
    let d := fun i => move (n+1) s c (h i) (r i)
    let P := fun y => w (n+1) s y *
      (∑ i, m i*plus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    let Q := fun y => w (n+1) s y *
      (∑ i, m i*minus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    IntegrableOn P (Ioi (0:ℝ)) ∧ IntegrableOn Q (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), P y) = FG.J (n+1) s 0*value (bill s l h g m)/2 ∧
      (∫ y in Ioi (0:ℝ), Q y) = FG.J (n+1) s 0*value (bill s l h g m)/2 := by
  exact integrals hn hs hm hc hx
    (le_antisymm (hx c hc) (hv.symm.trans_le (bound hm ha g b x)))

theorem choose (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    ∃ c∈Ioo (-1:ℝ) 1, ∃ b x, optimal (bill s l h g m) b x ∧
      bill s l h g m c b x = value (bill s l h g m) ∧
    let r := fun i => g i-l i x-b*h i
    let d := fun i => move (n+1) s c (h i) (r i)
    let P := fun y => w (n+1) s y *
      (∑ i, m i*plus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    let Q := fun y => w (n+1) s y *
      (∑ i, m i*minus (n+1) (h i) (d i) (r i*(T s y)⁻¹))
    IntegrableOn P (Ioi (0:ℝ)) ∧ IntegrableOn Q (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), P y) = FG.J (n+1) s 0*value (bill s l h g m)/2 ∧
      (∫ y in Ioi (0:ℝ), Q y) = FG.J (n+1) s 0*value (bill s l h g m)/2 := by
  have hh := marked hn hs hm l h g
  obtain ⟨b,x,hx⟩ := (BCQ.saddle hh).1
  obtain ⟨c,hc,hlo⟩ := hh.2
  have he := le_antisymm (hx c hc) (hlo b x)
  exact ⟨c,hc,b,x,hx,he,integrals hn hs hm hc hx he⟩

end Planar.BDS
