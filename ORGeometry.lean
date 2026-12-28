import ORTheta
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

open OP
theorem first (h : PR.Solid A) (h₀ : 0∈interior A) (g : Dual n) : 0≤supVal A g := by
  have hh := sup_mem h (interior_subset h₀) g
  rwa [map_zero] at hh

theorem scaled (h : PR.Solid A) (h₀ : 0∈interior A)
    (hc : PR.Solid C) (hc₀ : 0∈interior C) (ht : Touch D x q) :
    weight C D x*(reach A x*gauge C x)≤supVal A q := by
  have hG := gauge_good hc hc₀ ht.nz
  have hu := ray_le h h₀ ht.nz q
  rw [ht.eq] at hu
  rw [weight,←mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hG.ne',mul_comm]
  exact hu

theorem bounds (hp : Pair A B C) (hd : PR.Solid D) (hd₀ : 0∈interior D)
    (hc : Touch C x p) (ht : Touch D x q) :
    weight C D x≤(supVal A q+supVal B q)/2 ∧ 1≤weight C D x*supVal D p := by
  have hG := gauge_good hp.c hp.c0 hc.nz
  have hT := gauge_good hd hd₀ hc.nz
  constructor
  · have hh' := ray_le hp.c hp.c0 hc.nz q
    rw [ht.eq,reach,inv_mul_eq_div] at hh'
    apply le_trans hh'
    rw [←sup_midpoint hp.a hp.b hp.c hp.mid q]
    linarith
  · rw [weight,div_mul_eq_mul_div,le_div_iff₀ hG,one_mul]
    have h := ray_le hd hd₀ hc.nz p
    rw [hc.eq,reach,inv_mul_le_iff₀ hT] at h
    exact h

theorem geometric {κ : ℝ} (hk : 0<κ) (hi : κ≤t) (hi' : κ≤1-t)
    (hp : Pair A B C) (hq : D=ON.segment A B t)
    (hd : PR.Solid D) (hd₀ : 0∈interior D)
    (hc : Touch C x p) (ht : Touch D x q) :
    weight C D x≤1/κ ∧
    |(supVal B q-supVal A q)-weight C D x*(supVal B p-supVal A p)| ≤
      (1/κ^2+1/κ)*OP.loss A B C x := by
  have hl := sup_midpoint hp.a hp.b hp.c hp.mid p
  rw [hc.support] at hl
  have hG := gauge_good hp.c hp.c0 hc.nz
  have hT := gauge_good hd hd₀ hc.nz
  have hh := weight_pos hp.c hp.c0 hd hd₀ hc.nz
  have hi₀ : t∈Icc (0:ℝ) 1 := ⟨hk.le.trans hi,sub_nonneg.mp (hk.le.trans hi')⟩
  have he (g) : (1-t)*supVal A g+t*supVal B g=supVal D g := by
    rw [hq,OQ.support hp.a hp.b hi₀]
  obtain ⟨h₁,h₂⟩ := bounds hp hd hd₀ hc ht
  rw [← he] at h₂
  have h₃ := ray_le hp.a hp.a0 hc.nz p
  have h₄ := ray_le hp.b hp.b0 hc.nz p
  rw [hc.eq] at h₃ h₄
  exact compare hk hi hi' hh (first hp.a hp.a0 p) (first hp.b hp.b0 p)
    (by rw [←hl,mul_one]) h₃ h₄
    (scaled hp.a hp.a0 hp.c hp.c0 ht) (scaled hp.b hp.b0 hp.c hp.c0 ht)
    ((he q).trans ht.support) (by rw [OP.loss,add_mul,← sub_sub])
    h₁ h₂ (first hp.a hp.a0 q) (first hp.b hp.b0 q)

end Planar.OR
