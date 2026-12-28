import QLPush

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

/-- The closed cone bounds keep upper semicontinuity even on facets.
The lower radial endpoint has zero density. -/
theorem density_usc (k : ℕ) (hD : 0 < D) : UpperSemicontinuous (density k D) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c ≤ 0
  · have h : density k D ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun x => hc.trans (density_nn k hD x)
    rw [h]
    exact isClosed_univ
  let a := Real.exp (-1/D)
  let r := fun x : X k => max a x.1
  let f := fun x : X k => 2*D*weight D (r x)/(r x)^(k+1)
  have hr : Continuous r := continuous_const.max continuous_fst
  have hp (x : X k) : 0 < r x := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hw : Continuous (fun x => weight D (r x)) :=
    continuous_const.add (continuous_const.mul (hr.log (fun x => (hp x).ne')))
  have hf : Continuous f := (continuous_const.mul hw).div (hr.pow _)
    (fun x => (pow_pos (hp x) _).ne')
  let K := {x : X k | x.1 ≤ 1 ∧ ∀ i, x.2 i ∈ Icc 0 x.1}
  have hK : IsClosed K := by
    have hi : IsClosed {x : X k | x.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    refine hi.inter (show IsClosed {x : X k | ∀ i, x.2 i ∈ Icc 0 x.1} from ?_)
    simp only [setOf_forall]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_fst)
  have he : density k D ⁻¹' Ici c = K ∩ f ⁻¹' Ici c := by
    ext x
    change c ≤ density k D x ↔ x ∈ K ∧ c ≤ f x
    have hh (hx : x ∈ body k D) : density k D x = f x := by
      have hl : a ≤ x.1 := ((mem_body hD).mp hx).1.1.le
      simp only [density,if_pos hx,f,r,max_eq_right hl]
    constructor
    · intro hx
      have hm := (density_pos hD).mp (lt_of_lt_of_le (lt_of_not_ge hc) hx)
      exact ⟨⟨hm.1.2,hm.2.2⟩,by rwa [← hh hm]⟩
    rintro ⟨hx,hf'⟩
    have hl : a < x.1 := by
      apply lt_of_not_ge
      intro h
      have hw0 : weight D a = 0 := by
        rw [weight,show a = Real.exp (-1/D) from rfl,Real.log_exp,mul_div_cancel₀ _ hD.ne']
        ring
      simp [f,r,max_eq_left h,hw0,hc] at hf'
    rwa [hh ((mem_body hD).mpr ⟨⟨hl,hx.1⟩,hx.2⟩)]
  rw [he]
  exact hK.inter (isClosed_Ici.preimage hf)

end Planar.QL
