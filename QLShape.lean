import QLCurve

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

theorem mem_body (hD : 0 < D) {x : X k} :
    x ∈ body k D ↔ x.1 ∈ band D ∧ ∀ i, x.2 i ∈ Icc 0 x.1 := by
  rw [mem_band hD,and_assoc]
  rfl

theorem body_convex (k : ℕ) (hD : 0 < D) : Convex ℝ (body k D) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,hx'⟩ := (mem_body hD).mp hx
  obtain ⟨hy,hy'⟩ := (mem_body hD).mp hy
  refine (mem_body hD).mpr ⟨convex_Ioc _ _ hx hy ha hb hab,fun i => ?_⟩
  change a*x.2 i+b*y.2 i ∈ Icc 0 (a*x.1+b*y.1)
  exact ⟨add_nonneg (mul_nonneg ha (hx' i).1) (mul_nonneg hb (hy' i).1),
    add_le_add (mul_le_mul_of_nonneg_left (hx' i).2 ha)
      (mul_le_mul_of_nonneg_left (hy' i).2 hb)⟩

theorem log_density (hD : 0 < D) {x : X k} (hx : x ∈ body k D) :
    Real.log (density k D x) = curve k D x.1 := by
  have hp := hx.1.1
  have hw := hx.2.1
  rw [density,if_pos hx,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hw.ne',Real.log_pow,curve]
  push_cast
  rfl

theorem shape (hD : 0 < D) (hk : (k:ℝ)+1 ≤ D^2) :
    ConcaveOn ℝ {x | 0 < density k D x} (fun x => Real.log (density k D x)) := by
  have he : {x | 0 < density k D x} = body k D := Set.ext fun _ => density_pos hD
  rw [he]
  refine ⟨body_convex k hD,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [log_density hD hx,log_density hD hy,log_density hD (body_convex k hD hx hy ha hb hab)]
  exact (curve_shape hD hk).2 ((mem_body hD).mp hx).1 ((mem_body hD).mp hy).1 ha hb hab

end Planar.QL
