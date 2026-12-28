import BCRBase
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCR
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ}


/-- The residual above the certificate is exactly the sum of two
nonnegative terms, one for each endpoint of the allowed price interval. -/
theorem decomposition (hm : ∀ i, 0≤m i) (ha : Certificate s l h m c a)
    (g : ι → ℝ) (b : ℝ) (x : Space (n+1)) :
    let P := ∑ i, m i*(price (n+1) s (-c)-a i)*max (g i-l i x-b*h i) 0
    let N := ∑ i, m i*(a i-(-negPrice (n+1) s c (h i)))*max (-(g i-l i x-b*h i)) 0
    bill s l h g m c b x - (∑ i, m i*a i*g i) = P + N ∧ 0≤P ∧ 0≤N := by
  obtain ⟨hp,hn⟩ := distances ha
  exact ⟨identity ha g b x,part_nonneg hm hp _,part_nonneg hm hn _⟩

theorem equality (hm : ∀ i, 0≤m i) (ha : Certificate s l h m c a)
    (g : ι → ℝ) (b : ℝ) (x : Space (n+1)) :
    bill s l h g m c b x = (∑ i, m i*a i*g i) ↔
      ∀ i, 0<m i →
        (0<g i-l i x-b*h i → a i=price (n+1) s (-c)) ∧
        (g i-l i x-b*h i<0 → a i= -negPrice (n+1) s c (h i)) := by
  obtain ⟨hp,hn⟩ := distances ha
  rw [←sub_eq_zero,identity ha g b x,
    add_eq_zero_iff_of_nonneg (part_nonneg hm hp _) (part_nonneg hm hn _),
    part_zero hm hp,part_zero hm hn]
  simp only [upper,lower,residual,Pi.neg_apply,neg_pos,sub_eq_zero]
  constructor
  · rintro ⟨h₁,h₂⟩ i hi
    exact ⟨fun h => (h₁ i hi h).symm,h₂ i hi⟩
  intro h
  exact ⟨fun i hi h' => ((h i hi).1 h').symm,fun i hi => (h i hi).2⟩

/-- For a fixed certificate, convergence of the objective to its lower
bound is equivalent to a separate one-sided condition at each positive
mass face. Neither translations nor scale parameters need to converge. -/
theorem asymptotic (hm : ∀ i, 0≤m i) (ha : Certificate s l h m c a)
    (g : ι → ℝ) (b : ℕ → ℝ) (x : ℕ → Space (n+1)) :
    Tendsto (fun j => bill s l h g m c (b j) (x j) - (∑ i, m i*a i*g i)) atTop (𝓝 0) ↔
      ∀ i, 0<m i →
        (a i<price (n+1) s (-c) →
          Tendsto (fun j => max (g i-l i (x j)-b j*h i) 0) atTop (𝓝 0)) ∧
        (-negPrice (n+1) s c (h i)<a i →
          Tendsto (fun j => max (-(g i-l i (x j)-b j*h i)) 0) atTop (𝓝 0)) := by
  obtain ⟨hp,hn⟩ := distances ha
  let Y := fun j => residual l h g (b j) (x j)
  simp_rw [identity ha g]
  rw [sum_limit (fun j => part_nonneg hm hp (Y j)) (fun j => part_nonneg hm hn (-Y j)),
    part_limit hm hp Y,part_limit hm hn (fun j => -Y j)]
  simp only [upper,lower,Y,residual,Pi.neg_apply,sub_pos]
  exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,fun h =>
    ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩

end Planar.BCR
