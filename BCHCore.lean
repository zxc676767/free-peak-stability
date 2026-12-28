import BCHSlice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


def core (G : Set (Space n)) (p : Space n) (t : ℝ) :=
  (fun u => t • p + u) '' ((1-t) • G)

theorem core_volume (G : Set (Space n)) (p : Space n) (ht : t≤1) :
    volume.real (core G p t)=(1-t)^n*volume.real G := by
  rw [core,PR.vol_translate,NI.smul_volume _ (sub_nonneg.mpr ht)]

/-- Convexity propagates a single transverse segment across a shrunken
translate of the full central section. -/
theorem thick (hv : Convex ℝ A) (hl : ∀ u∈G, e.symm (0,u)∈A)
    (hp : ∀ v∈Icc (-a) a, e.symm (v,p)∈A) (ht : t∈Ioc (0:ℝ) 1) :
    ∀ v∈Icc (-(t*a)) (t*a), ∀ u∈core G p t, e.symm (v,u)∈A := by
  rintro v h _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have h₁ := hp (v/t)
    ⟨(le_div_iff₀ ht.1).mpr (by rw [neg_mul,mul_comm];exact h.1),
      (div_le_iff₀ ht.1).mpr (by rw [mul_comm];exact h.2)⟩
  have h₂ := hv h₁ (hl u hu) ht.1.le (sub_nonneg.mpr ht.2) (by ring)
  rw [←map_smul,←map_smul,←map_add] at h₂
  have he : t • (v/t,p) + (1-t) • ((0:ℝ),u) =
      (v,t • p + (1-t) • u) := by
    ext <;> simp [mul_div_cancel₀ _ ht.1.ne']
  rw [he] at h₂
  exact h₂

end Planar.BCH
