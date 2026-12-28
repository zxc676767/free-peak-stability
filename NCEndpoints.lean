import NCNormalize
import NLGauge
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def geometric (n : ℕ) (s u v ε : ℝ) :=
  sSup (insert 0 {z | ∃ A B : Set (Space n), Pair s u v A B ∧
    NL.energy s u v A B ≤ ε ∧ NL.objective s u v A B = z})

theorem geometric_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    geometric n s u v = two n s u v := by
  ext ε
  unfold geometric two attainable
  congr 2
  ext z
  constructor
  · rintro ⟨A,B,p,he,hd⟩
    exact ⟨A,B,p,(p.energy_eq hn hs h.lo h.hi).le.trans he,(p.geom_dist hn hs h.lo h.hi).trans hd⟩
  · rintro ⟨A,B,p,he,hd⟩
    exact ⟨A,B,p,(p.energy_eq hn hs h.lo h.hi).ge.trans he,(p.geom_dist hn hs h.lo h.hi).symm.trans hd⟩

def Above (F : ℝ → ℝ) (c : ℝ) := ∀ b>c, ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε < b
def Below (F : ℝ → ℝ) (c : ℝ) := ∀ b<c, ∀ᶠ ε in 𝓝[>] (0:ℝ), b < F ε

variable {F G : ℝ → ℝ}
theorem Comparison.above (H : Comparison F G) (c : ℝ) : Above F c ↔ Above G c := by
  constructor
  · intro h b hb
    filter_upwards [h b hb,H.lower] with ε he hl
    exact hl.trans_lt he
  intro h b hb
  obtain ⟨x,hx,hy⟩ := exists_between hb
  obtain ⟨a,ha,he⟩ := H.upper (b-x) (sub_pos.mpr hy)
  filter_upwards [he,(scale_right ha).eventually (h x hx)] with ε hε hh
  change G (a*ε) < x at hh
  linarith

theorem Comparison.below (H : Comparison F G) (c : ℝ) : Below F c ↔ Below G c := by
  constructor
  · intro h b hb
    obtain ⟨x,hx,hy⟩ := exists_between hb
    obtain ⟨a,ha,he⟩ := H.upper (x-b) (sub_pos.mpr hx)
    have ht := scale_right (inv_pos.mpr ha)
    filter_upwards [ht.eventually he,ht.eventually (h x hy)] with ε hε hh
    change F (a⁻¹*ε) ≤ G (a*(a⁻¹*ε))+(x-b) at hε
    change x < F (a⁻¹*ε) at hh
    rw [mul_inv_cancel_left₀ ha.ne'] at hε
    linarith
  intro h b hb
  filter_upwards [H.lower,h b hb] with ε hl he
  exact he.trans_le hl

theorem Comparison.limit_iff (H : Comparison F G) (c : ℝ) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 c) ↔ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 c) :=
  tendsto_order.trans (((H.below c).and (H.above c)).trans tendsto_order.symm)

theorem endpoints (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (c : ℝ) :
    let F := normalized (FP.modulus n s)
    let G := normalized (geometric n s u v)
    (Above F c ↔ Above G c) ∧ (Below F c ↔ Below G c) ∧
    (Tendsto F (𝓝[>] (0:ℝ)) (𝓝 c) ↔ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 c)) := by
  rw [geometric_eq hn hs h]
  have H := normalized_compare hn hs h
  exact ⟨H.above c,H.below c,H.limit_iff c⟩
end Planar.NC
