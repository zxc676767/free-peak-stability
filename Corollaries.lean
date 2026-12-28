import Theorem86
import DensityExtrema
import EssentialPeak

/-! Direct product formulas and an intrinsic feasibility criterion for the
two prescribed moments. No unknown density occurs on the right hand side. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry

theorem I_lift {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : -1 < p) :
    I n p = I 3 p / (∏ j ∈ Finset.Icc 4 n, (p + (j : ℝ))) := by
  rw [I_eq n hp,I_eq 3 hp,Lift.moment,Lift.moment,Lift.b_integral hp hn,
    Lift.b_integral hp (show 3 ≤ 3 by decide)]
  have h : Finset.Icc (4:ℕ) 3 = ∅ := by decide
  rw [h,Finset.prod_empty,div_one,mul_one,← mul_div_assoc,mul_one]

theorem functional_closed {n : ℕ} (hn : 3 ≤ n) {s α : ℝ} (hs : 0 < s) (ha : α < 1+s) :
    functional n s α = 6*V*s^n * (I n (1/s))^(α-1) * Cubic.P ((1-α)/s) := by
  rw [functional_eq hn hs ha,Lift.normalized_eq hn V hs ha,Cubic.scaled,
    I_eq n (show -1 < 1/s by linarith [one_div_pos.mpr hs])]

variable {s q r H : ℝ} {f : Plane → ℝ}

theorem Admissible.range (hf : Admissible s q r H f) (hs : 0 < s)
    (hq : 0 < q) (hu : q ≤ 1) :
    0 ≤ H ∧ r ∈ Icc (0:ℝ) 1 ∧ (0 < H → H < r ∧ r < 1) := by
  have hd : Radius (densityRadius s f) := (hf.1.toShape_spec hs).radius_spec
  obtain ⟨μ,hμ,hm,he⟩ := hd.law
  have er := hf.2.1.symm.trans (mStar_eq hm he hq)
  have eh := hf.2.2.symm.trans (radius_moments hm he hq).1
  refine ⟨eh.symm ▸ momH_nonneg hm hq, er.symm ▸ momR_mem hm hq, ?_⟩
  intro hh
  rw [eh] at hh
  have hne := mt (momH_eq_zero_iff hm hq).mpr hh.ne'
  rw [eh,er]
  exact ⟨by linarith only [moment_diff hm hq,
    momR_strict hm (show 0 < q+1 by linarith) hne], momR_lt_one hm hq hu hne⟩

theorem feasible_iff (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1) :
    (∃ f, Admissible s q r H f) ↔
      (H = 0 ∧ r ∈ Icc (0:ℝ) 1) ∨
      (0 < H ∧ H < r ∧ r < 1 ∧ ∃ b ∈ Ioo (0:ℝ) 1,
        r ≤ pureMoment q b ∧
        H/r = (∫ t in b..(1:ℝ), (1-t)*t^(q-2))/(∫ t in b..(1:ℝ), t^(q-2))) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hh,hr,hpos⟩ := hf.range hs hq hu
    rcases hh.eq_or_lt with he|hp
    · exact Or.inl ⟨he.symm,hr⟩
    obtain ⟨p,b,c⟩ := candidate_exists (hf.1.toShape_spec hs).radius_spec hf.2 hq hu hp
    obtain ⟨h1,h2⟩ := hpos hp
    obtain ⟨ep,eb⟩ := c.formulas hq
    refine Or.inr ⟨hp,h1,h2,b,c.knot,?_,eb⟩
    exact (div_le_one (pureMoment_pos q c.knot)).mp (by linarith only [ep,c.initial.1])
  · rintro (⟨rfl,hr⟩|⟨hh,h1,_,b,hb,hl,he⟩)
    · obtain ⟨z,hz⟩ := unit_ball_body.nonempty
      obtain ⟨hf,h⟩ := affine_density_attains hs unit_ball_body hz hr
      exact ⟨_,hf,(h q hq).1,by rw [radiusH,(h q hq).1,
        (h (q+1) (by linarith)).1,sub_self]⟩
    · let p := 1-r/pureMoment q b
      have hr := hh.trans h1
      have hu' := pureMoment_pos q hb
      have hp : p ∈ Ico (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr ((div_le_one hu').mpr hl),sub_lt_self _ (div_pos hr hu')⟩
      have e : mStar (Dplus p b) q = r := by
        rw [Dplus_scale p hb hq,show 1-p = r/pureMoment q b by unfold p;ring,
          div_mul_cancel₀ _ hu'.ne']
      rw [tailRatio_complement q hb] at he
      have c : Candidate q r H p b := by
        refine ⟨hp,hb,e,?_⟩
        rw [radiusH,Dplus_ratio p hb hq,e]
        linarith only [(div_eq_iff hr.ne').mp he]
      obtain ⟨f,hf,_⟩ := density_attains hs c
      exact ⟨f,hf⟩

end Planar.Geometry
