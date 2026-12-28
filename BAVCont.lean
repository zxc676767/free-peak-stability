import BAVLaw

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

variable {X Y : Set (Space (m+2))} {q : Space (m+2)} {f : ℝ → Space (m+2) → ℝ}

theorem continuous_error (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hk : PR.Solid X) (hb : PR.Solid Y) (hf : Realizes s X Y q f) :
    ContinuousOn (fun t => V.errorV s (f t)) (Ioi 0) := by
  obtain ⟨P,hP,h₀,he⟩ := OU.positive_polynomial hk hb
  let V₀ := volume.real X
  let x := NI.first (m+2) V₀ P
  let z := NI.second (m+2) V₀ P
  let A := NI.tail V₀ P
  let R := FG.series m s x z (FG.rest m s A)
  have hu (t : ℝ) (ht : 0<t) :
      R t 0≠0 ∧ V.errorV s (f t)=FG.vgap (m+2) s (R t) := by
    have hvol (y : ℝ) (hy : 0<y) :
        volume.real (level (f t) y)=V₀*(FG.poly m x z A t ∘ T s) y := by
      have hv := T_pos s hy
      have hq := div_pos ht hv
      rw [level_volume hf ht hy.le,OU.mixed_volume hk hb hv ht,←OU.positive_volume hk hb hq,
        ←he _ hq.le]
      exact NI.poly_formula hP hk.pos h₀ hv t
    obtain ⟨ha,hb'⟩ := FG.volume_rules (by omega) hs (hf t ht).1 hvol
    rw [FG.poly_moment hs x z A t (by decide : 0≤2)] at ha
    rw [FG.vgap,FG.poly_moment hs x z A t (by decide : 0≤2),
      FG.poly_moment hs x z A t (by decide : 1≤2),FG.poly_moment hs x z A t (by decide : 2≤2)] at hb'
    exact ⟨right_ne_zero_of_mul_eq_one ha,hb'⟩
  have hm (i : ℕ) : ContinuousOn (fun t => R t i) (Ioi 0) := by
    unfold R FG.series FG.rest
    fun_prop
  have hn (t : ℝ) (ht : t∈Ioi (0:ℝ)) : R t 0≠0 := (hu t ht).1
  have hh : ContinuousOn (fun t => FG.vgap (m+2) s (R t)) (Ioi 0) :=
    continuousOn_const.sub (((hm 2).div (hm 0) hn).sub (((hm 1).div (hm 0) hn).pow 2))
  exact hh.congr fun t ht => (hu t ht).2

end Planar.BAV