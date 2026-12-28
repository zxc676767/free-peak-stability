import MinusMatch
import MinusGauges

/-! Proposition 8.7 for all q > 0. The only existence input to the final
density theorem is the feasibility of the original pair. -/
noncomputable section
open MeasureTheory Set
namespace Planar
variable {q r H a c : ℝ} {D : ℝ → ℝ}

theorem MinCandidate.gap (h : MinCandidate q r H a c) (hq : 0 < q)
    (hd : Radius D) (hp : Prescribed D q r H) :
    let z := fun t => (1-D t)/t
    radiusW D q - radiusW (bent a c) q =
        piM q (fun t => (z t - c*hinge a t)^2) + 2*c*contact q a z ∧
    piM q (fun t => (z t - c*hinge a t)^2) ≤ radiusW D q - radiusW (bent a c) q := by
  obtain ⟨μ,hμ,_,he⟩ := hd.law
  obtain ⟨h0,h1⟩ := hp.moments hq (nice_cdfL μ) he
  obtain ⟨e0,e1⟩ := h.matches hq
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-D t)/t = cdfL μ t := by
    rw [he t ht,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']
  have hi := matched_gap hq h.knot.1.le (nice_cdfL μ) (h0.trans e0.symm) (h1.trans e1.symm)
  have hn := (contact_nonneg hq h.knot.1.le (nice_cdfL μ) (fun t _ => (cdfL_mem μ t).1)).1
  dsimp only
  rw [radiusW_eq_auxW q he,bent_auxW,hi,contact,contact,
    pi_congr (g:=fun t => (cdfL μ t-c*hinge a t)^2) q
      (f:=fun t => ((1-D t)/t-c*hinge a t)^2) (fun t ht => by simp only [hz t ht]),
    pi_congr (g:=fun t => back a t*cdfL μ t) q
      (f:=fun t => back a t*((1-D t)/t)) (fun t ht => by simp only [hz t ht])]
  exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h.slope.le) hn)⟩

theorem radius_minimum87 (hq : 0 < q) (hh : 0 < H)
    (feasible : ∃ D, Radius D ∧ Prescribed D q r H) :
    ∃ a c, MinCandidate q r H a c ∧
      IsLeast {w : ℝ | ∃ D, Radius D ∧ Prescribed D q r H ∧ radiusW D q = w}
        (piM q (fun t => (c*hinge a t)^2) - (1-r)^2) ∧
      ∀ D, Radius D → Prescribed D q r H →
        (radiusW D q = piM q (fun t => (c*hinge a t)^2) - (1-r)^2 ↔
          ∀ t ∈ Ioo (0:ℝ) 1, D t = bent a c t) := by
  obtain ⟨D,hd,hp⟩ := feasible
  obtain ⟨a,c,h⟩ := minCandidate_exists_pos hd hp hq hh
  refine ⟨a,c,h,?_⟩
  rw [← h.value hq]
  refine ⟨⟨⟨_,bent_radius h.knot h.slope h.cap,h.dataPair,rfl⟩,?_⟩,
    fun _ he hE => (h.optimal hq he hE).2⟩
  rintro _ ⟨E,he,hE,rfl⟩
  exact (h.optimal hq he hE).1

namespace Geometry

theorem proposition87 {s : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hh : 0 < H) (feasible : ∃ f, Admissible s q r H f) :
    q*H < 1-r ∧ ∃ a c,
      a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ c*(1-a) ≤ 1 ∧
      c = (1-r)/rho q (hinge a) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, piM q (hinge x)/rho q (hinge x) = (1-r+H)/(1-r) ↔ x = a) ∧
      Prescribed (bent a c) q r H ∧
      IsLeast (attainableW s q r H) (piM q (fun t => (c*hinge a t)^2) - (1-r)^2) ∧
      (∀ f, Admissible s q r H f →
        (radiusW (densityRadius s f) q = piM q (fun t => (c*hinge a t)^2) - (1-r)^2 ↔
          ∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = bent a c t) ∧
        (radiusW (densityRadius s f) q = piM q (fun t => (c*hinge a t)^2) - (1-r)^2 ↔
          ∃! z, z ∈ closure (positive f) ∧
            f = fromShape s (gaugeHeight (closure (positive f)) z a c))) ∧
      (∀ f, Admissible s q r H f ∧
          radiusW (densityRadius s f) q = piM q (fun t => (c*hinge a t)^2) - (1-r)^2 ↔
        MinusFamily s a c f) := by
  obtain ⟨f,hf⟩ := feasible
  have hd := (hf.1.toShape_spec hs).radius_spec
  obtain ⟨a,c,h⟩ := minCandidate_exists_pos hd hf.2 hq hh
  refine ⟨hf.2.strict_H hd hq hh,a,c,h.knot,h.slope,h.cap,(h.params hq).1,
    fun _ hx => h.knot_iff hq hx,h.dataPair,?_⟩
  rw [← h.value hq]
  exact ⟨minus_minimum h hs hq, fun _ hE => minus_equality h hs hq hE,
    fun _ => minus_family_iff h hs hq⟩

end Geometry
end Planar
