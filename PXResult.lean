import PXEnds
import OKStrictAspect

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

variable {e₀ : KG.E ≃L[ℝ] Space 2}

/-- In both orientations the ratio is in the same closed interval.
Saturation at either endpoint forces both graphs to be affine. -/
def Ordered (S : KG.Profile A) (d p k g l r : ℝ) : Prop :=
  0 < l ∧ l < r ∧ d ≤ (p+g)*l ∧ d ≤ (p+k)*r ∧
  r/l ∈ Icc (p/k) (g/p) ∧
  (r/l = p/k ↔ trapezoid S ∧ d = (p+k)*r) ∧
  (r/l = g/p ↔ trapezoid S ∧ d = (p+g)*l)

theorem ordered {S : KG.Profile A} (h : Parallel S d p g)
    (hk : 0<k) (hp : k<p) {l r : ℝ} (hl : 0<l) (hsum : l+r=size S 0+size S 1)
    (h₁ : d≤(p+g)*l) (h₂ : d≤(p+k)*r) : Ordered S d p k g l r := by
  have h₃ := h.cap
  have h₄ := h.sharp
  rw [← hsum] at h₃ h₄
  have hp' := hk.trans hp
  have hlo : p*l ≤ k*r := by linarith only [h₂,h₃]
  have hhi : p*r ≤ g*l := by linarith only [h₁,h₃]
  have hr : l<r := lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hp hl).trans_le hlo) hk.le
  refine ⟨hl,hr,h₁,h₂,⟨(div_le_div_iff₀ hk hl).mpr (by linarith only [hlo]),
    (div_le_div_iff₀ hl hp').mpr (by linarith only [hhi])⟩,?_,?_⟩
  · rw [div_eq_div_iff hl.ne' hk.ne',← h₄]
    constructor
    · intro he;constructor <;> linarith only [he,h₂,h₃]
    · rintro ⟨ha,hb⟩;linarith only [ha,hb]
  rw [div_eq_div_iff hl.ne' hp'.ne',← h₄]
  constructor
  · intro he;constructor <;> linarith only [he,h₁,h₃]
  · rintro ⟨ha,hb⟩;linarith only [ha,hb]

def Located (S : KG.Profile A) (t d p k g : ℝ) : Prop :=
  (t = S.left ∧ Ordered S d p k g (size S 0) (size S 1)) ∨
  (t = S.left+S.width ∧ Ordered S d p k g (size S 1) (size S 0))

theorem locate {S : KG.Profile A} (h : Parallel S d p g)
    (hk : 0<k) (hp : k<p) (ht : t ∈ Icc S.left (S.left+S.width))
    (h₀ : S.left < t → d ≤ (p+k)*size S 0)
    (h₁ : t < S.left+S.width → d ≤ (p+k)*size S 1) :
    Located S t d p k g := by
  have hl := left_mem_Icc.mpr (zero_le_one' ℝ)
  have hr := right_mem_Icc.mpr (zero_le_one' ℝ)
  rcases ht.1.eq_or_lt with he|he
  · exact .inl ⟨he.symm,ordered h hk hp (h.pos _ hl) rfl (h.thick _ hl)
      (h₁ (he ▸ lt_add_of_pos_right _ S.pos))⟩
  have hR := ordered h hk hp (h.pos _ hr) (add_comm _ _) (h.thick _ hr) (h₀ he)
  rcases ht.2.eq_or_lt with hh|hh
  · exact .inr ⟨hh,hR⟩
  have hL := ordered h hk hp (h.pos _ hl) rfl (h.thick _ hl) (h₁ hh)
  exact False.elim (not_lt_of_ge hR.2.1.le hL.2.1)

/-- The segment test together with the multiplier's contact condition
locates the vertex on the shorter supporting edge of the limiting body.
The numerical ratio is constrained even if the other two arcs are curved. -/
theorem classify (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L c)
    (hX : PR.Solid X) (hv : volume.real X=1) (hx : x∈X)
    (ht : LX.Test X P J B L c) (hseg : P=segment ℝ a b) (hn : a≠b)
    (hsurf : M.surface e₀ (NJ.center X x)) (hw : Weight μ w (B c+L (-c)))
    (hp : M.test e₀ w P)
    (hc : ∀ᵐ ω ∂μ, 0<M.obs (e₀ ⁻¹' NJ.center X x) ω → w ω ≤ B c+B (-c)) :
    ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
      (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧ e (0,‖b-a‖) = b-a ∧
      ∃ S : KG.Profile (e ⁻¹' X), Parallel S ‖b-a‖ (B c) (L (-c)) ∧
        Located S (e.symm x).1 ‖b-a‖ (B c) (B (-c)) (L (-c)) := by
  have hk := (OK.fit hs hq (OK.at_peak hs (OK.left hs) hq ha)).2.1
  have hkp := (one_lt_div hk).mp (OK.aspect_strict hs hq ha).2
  have hR : 0<B c+L (-c) := by
    letI := LB.ν_prob hs
    letI := LB.unit_prob
    obtain ⟨_,hl⟩ := hq.2
    have hne : -c ∈ Ioo (-1:ℝ) 1 := ⟨neg_lt_neg ha.1.2,by linarith only [ha.1.1]⟩
    exact add_pos (hk.trans hkp) (HP.quantile_pos hl hne)
  subst P
  obtain ⟨e,he,hN,he',S,h⟩ := parallel hX hv ht hR rfl hn
  rw [PH.center_move] at hsurf hc
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have hm := end_prices (LH.body hX) hx ht.left hsurf hw hp hc he he' hd S
  exact ⟨e,he,hN,he',S,h,locate h hk hkp (S.support _ (show e.symm x ∈ e ⁻¹' X by
    simpa using hx)) hm.1 hm.2⟩

end Planar.PX
