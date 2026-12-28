import PGData
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}

theorem inj (e : E ≃L[ℝ] Space 2) : Function.Injective (point e) := by
  intro p q hp
  ext y
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [←point_eq,←point_eq,hp]

def Hom (U : Dual 2 → ℝ) := ∀ p, ∀ t : ℝ, 0<t → U (t • p)=t*U p

theorem by_form (h : Hom U) {p : Dual 2} {x : E} {t : ℝ} (ht : 0<t)
    (he : point e p=t • x) : U p=t*U (form e x) := by
  have hh : p=t • form e x := by
    apply inj e
    rw [he]
    change _ = t • point e (form e x)
    rw [point_form]
  rw [hh,h _ _ ht]

theorem angular_eq (d : Axis μ) (h : Hom U) {p : Dual 2} {ω : Ω}
    (ha : d.a ω=p (e (1,0))) (hb : d.b ω=p (e (0,1))) :
    angular (data d) e U ω=U p := by
  have he : point e p=(d.a ω,d.b ω) := by rw [ha,hb];rfl
  simp only [angular,data,chain,Pi.neg_apply]
  rcases lt_trichotomy 0 (d.b ω) with hh|hh|hh
  · have hu : U p=d.b ω*U (form e (-(-d.a ω/d.b ω),1)) := by
      apply by_form h hh
      rw [he]
      ext <;> simp [mul_div_cancel₀ _ hh.ne']
    simp [hu,hh.ne',max_eq_left hh.le,max_eq_right (neg_nonpos.mpr hh.le),mul_comm]
  · have hz := hh.symm
    rw [hz] at he
    rcases lt_trichotomy 0 (d.a ω) with ht|ht|ht
    · have hu : U p=d.a ω*U (form e (1,0)) := by
        apply by_form h ht
        rw [he]
        ext <;> simp
      simp [hz,hu,max_eq_left ht.le,max_eq_right (neg_nonpos.mpr ht.le)]
    · have hu := h p 2 (by norm_num)
      have hp : p=0 := inj e (by rw [he,←ht]; simp [point])
      rw [hp,smul_zero] at hu
      have h₀ : U 0=0 := by linarith
      simp [hz,hp,h₀,←ht]
    have hu : U p=(-d.a ω)*U (form e (-1,0)) := by
      apply by_form h (neg_pos.mpr ht)
      rw [he]
      ext <;> simp
    simp [hz,hu,max_eq_right ht.le,max_eq_left (neg_nonneg.mpr ht.le)]
  have hu : U p=(-d.b ω)*U (form e (-(-d.a ω/(-d.b ω)),-1)) := by
    apply by_form h (neg_pos.mpr hh)
    rw [he]
    ext <;> simp [mul_div_cancel₀ _ hh.ne]
  simp [hu,hh.ne,max_eq_right hh.le,max_eq_left (neg_nonneg.mpr hh.le),mul_comm]
end Planar.PG
