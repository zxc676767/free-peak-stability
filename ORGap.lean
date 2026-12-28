import OQConclusion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

theorem closed_exact (hx : PR.Solid X) (hy : PR.Solid Y)
    (hu : 0≤u) (hv : v≤1) (ha : 0<a) (ht : t∈Ioo u v) :
    ∃ r∈Ioo u v, size X Y t=chord (size X Y) u v t+
      ((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*size X Y r*a^2*energy X Y a r := by
  let P := path X Y
  have hi : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu hv
  have hp (s) (hs : s∈Icc u v) : 0<P.eval s := pos hx hy (hi hs)
  have h₁ (s) (hs : s∈Icc u v) :
      HasDerivAt (ON.radius m P) (deriv (ON.radius m P) s) s :=
    (radius_diff m (hp s hs)).differentiableAt.hasDerivAt
  have h₂ (s) (hs : s∈Ioo u v) := radius_second m (hp s (Ioo_subset_Icc_self hs))
  obtain ⟨r,hr,he⟩ := ON.rolle ht h₁ h₂
  refine ⟨r,hr,?_⟩
  have hs := (ht.1.trans ht.2).le
  have hw (s) (h : s∈Icc u v) : size X Y s=ON.radius m P s := by
    rw [size,ON.radius,value hx hy (hi h)]
  rw [hw t (Ioo_subset_Icc_self ht),hw r (Ioo_subset_Icc_self hr),he,chord,chord,
    hw u ⟨le_rfl,hs⟩,hw v ⟨hs,le_rfl⟩,OQ.energy]
  dsimp only [P]
  field_simp
  ring


def gap (X Y : Set (Space (m+2))) (d t : ℝ) :=
  ((m+2:ℕ):ℝ)*(size X Y t-chord (size X Y) 0 1 t)/d^2

def factor (m : ℕ) (t : ℝ) :=
  ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)

theorem gap_exact (hx : PR.Solid X) (hy : PR.Solid Y) (ha : 0<a)
    (ht : t∈Ioo (0:ℝ) 1) :
    ∃ r∈Ioo (0:ℝ) 1, gap X Y a t = factor m t*(size X Y r*energy X Y a r) := by
  obtain ⟨r,hr,h⟩ := closed_exact hx hy (le_refl 0) (le_refl 1) ha ht
  refine ⟨r,hr,?_⟩
  rw [gap,h,factor]
  field_simp
  ring

theorem size_limit (hx : PR.Solid X) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T)
    (hi : ∀ j, τ j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => size (S j) (T j) (τ j)) atTop
      (𝓝 ((volume.real X)^(1/((m+2:ℕ):ℝ)))) := by
  have hi' := fun j => Ioo_subset_Icc_self (hi j)
  have hv := (hS.interval hT hx hs ht hi').mass hx (fun j => stable (hs j) (ht j) (hi' j))
  exact hv.rpow_const (Or.inl hx.pos.ne')

end Planar.OR
