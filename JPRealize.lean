import JPCert

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {R T : Measure ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {M : Measure (Vec n)} {p : Vec n → ℝ}

theorem Cert.realize (h : Cert M R v a) :
    ∃ p, Density M p ∧ variance M p = v ∧ thirdMoment M p = a ∧ M.map (QP.centered M p) = R := by
  letI := h.prob
  obtain ⟨U,g,hU⟩ := h.has
  obtain ⟨p,c,hp,hn,hs,he,ha⟩ := g.law
  rw [Measure.map_id] at he
  have hi : info p =ᵐ[M] (fun x => U x+c) := ha.mono fun _ hx => hx.2
  have hm : entropy M p = c := by
    rw [entropy,integral_congr_ae hi,integral_add g.moments.one (integrable_const _),g.moments.mean]
    simp
  have hc : QP.centered M p =ᵐ[M] U := hi.mono fun x hx => by simp [QP.centered,hx,hm]
  exact ⟨p,⟨hp,hn,hs,he,ha.mono (fun _ hx => hx.1),
    (g.moments.one.add (integrable_const _)).congr hi.symm,g.moments.two.congr
      (hc.pow_const 2).symm,g.moments.three.congr (hc.pow_const 3).symm⟩,
    (integral_congr_ae (hc.pow_const 2)).trans g.moments.variance,
    (integral_congr_ae (hc.pow_const 3)).trans g.moments.third,
    (Measure.map_congr hc).trans hU.map_eq⟩

def divide (R : Measure ℝ) (v : ℝ) := R.map (fun x => x / Real.sqrt v)

theorem Cert.same (h : Cert M R v a) (hp : Density M p) :
    variance M p = v ∧ thirdMoment M p = a ∧ stdLaw M p = divide R v := by
  obtain ⟨q,hq,hv,ha,hr⟩ := h.realize
  obtain ⟨ev,ea,el⟩ := hp.same hq
  refine ⟨ev.trans hv,ea.trans ha,el.trans ?_⟩
  rw [divide,← hr,Measure.map_map (by fun_prop)
    (show Measurable (QP.centered M q) from hq.meas.log.neg.sub measurable_const),stdLaw]
  unfold std
  rw [hv]
  rfl

theorem density_cert [IsProbabilityMeasure M] (hp : Density M p) :
    Cert M (M.map (QP.centered M p)) (variance M p) (thirdMoment M p) := by
  have hm : Measurable (QP.centered M p) := hp.meas.log.neg.sub measurable_const
  refine ⟨inferInstance,QP.centered M p,⟨measurable_id,⟨hm,hp.finite.sub (integrable_const _),
    hp.second,hp.third,?_,rfl,rfl⟩,p,entropy M p,hp.meas,hp.nn,hp.shape,
    by rw [Measure.map_id,hp.law],?_⟩,hm,rfl⟩
  · simp only [QP.centered]
    rw [integral_sub hp.finite (integrable_const _),integral_const,measureReal_univ_eq_one,
      one_smul,entropy,sub_self]
  · exact hp.pos.mono fun x hx => ⟨hx,by simp [QP.centered,info]⟩

theorem void : Cert (raw 0) (Measure.dirac 0) 0 0 := by
  have he : QL.unif 0 = id := funext fun _ => Subsingleton.elim _ _
  have hh := uniform 0
  rw [he] at hh
  exact ⟨inferInstance,_,hh,measurable_const,by simp⟩

end Planar.JP
