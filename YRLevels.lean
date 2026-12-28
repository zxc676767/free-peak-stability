import YRPair

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}

theorem levels_strong (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hy : 0<y) (ht : 0<t) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/(l j*d j)) atTop (𝓝 β))
    (hb : Tendsto (fun j => (l j*d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Strong (fun j ω => (power (sectionAt s (l j) y (G j)) ω -
      power (shell (sectionAt s (l j) t (G j)) (Z j) (k j)) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => power Y ω*(((T s y)⁻¹-(T s t)⁻¹)*F ω-(β+nu Y 0 ω x))) := by
  have h := pair hk hz hf hr hd hd' hl hl' hG hy ht
  have h₁ := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => t) (b:=fun _ => t+1)
    (fun _ => ht) (fun _ => lt_add_one _)
  have h₂ : Tendsto (fun j => l j*d j) atTop (𝓝 0) := by
    simpa only [zero_mul] using hl'.mul hd'
  have h₃ := affine (d:=fun j => l j*d j) h₁.pos hk hz h₁.first h₁.left
    (fun j => mul_pos (hl j) (hd j)) h₂ hκ ha hb
  refine (difference (F:=fun ω => ((T s y)⁻¹-(T s t)⁻¹)*F ω) h h₃).congr ?_ (fun _ => rfl)
  filter_upwards [hG] with j hj
  intro ω
  rw [PC.sections (R j) (hl j) hj.2 hy,PC.sections (R j) (hl j) hj.2 ht]
  rfl

/-- Signed radial density of the normalized observation section minus a
moving homothetic copy of the normalized reference section. -/
theorem levels (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hy : 0<y) (ht : 0<t) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/(l j*d j)) atTop (𝓝 β))
    (hb : Tendsto (fun j => (l j*d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Tendsto (fun j => ∫ ω, |(power (sectionAt s (l j) y (G j)) ω -
      power (shell (sectionAt s (l j) t (G j)) (Z j) (k j)) ω)/(((m+2:ℕ):ℝ)*(l j*d j)) -
      power Y ω*(((T s y)⁻¹-(T s t)⁻¹)*F ω-(β+nu Y 0 ω x))| ∂σ (m+2)) atTop (𝓝 0) :=
  (levels_strong hk hz hf hr hd hd' hl hl' hG hy ht hκ ha hb).error

theorem levels_of_limits (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hy : 0<y) (ht : 0<t)
    (ha : Tendsto (fun j => (k j-1)/(l j*d j)) atTop (𝓝 β))
    (hb : Tendsto (fun j => (l j*d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Strong (fun j ω => (power (sectionAt s (l j) y (G j)) ω -
      power (shell (sectionAt s (l j) t (G j)) (Z j) (k j)) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => power Y ω*(((T s y)⁻¹-(T s t)⁻¹)*F ω-(β+nu Y 0 ω x))) := by
  have h := ((hl'.mul hd').mul ha).const_add (1:ℝ)
  rw [zero_mul,zero_mul,add_zero] at h
  have h₁ : Tendsto k atTop (𝓝 1) := h.congr' (Eventually.of_forall fun j =>
    QB.scale_identity (mul_pos (hl j) (hd j)) (k j))
  let k' := fun j => max (1/2) (k j)
  have hκ (j) : 0<k' j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have he : ∀ᶠ j in atTop, k' j=k j :=
    (h₁.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).mono fun _ hj => max_eq_right hj.le
  have ha' : Tendsto (fun j => (k' j-1)/(l j*d j)) atTop (𝓝 β) :=
    ha.congr' (he.mono fun j hj => by dsimp only;rw [hj])
  refine (levels_strong hk hz hf hr hd hd' hl hl' hG hy ht hκ ha' hb).congr ?_ (fun _ => rfl)
  filter_upwards [he] with j hj
  intro ω
  rw [hj]

end Planar.YR
