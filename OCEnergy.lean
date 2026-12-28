import OCView
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

variable {A B C : ℕ → Set (Space 2)} {w : ℕ → Space 2} {δ : ℕ → ℝ}
  {q : ℕ → ℕ} {U : Dual 2 → ℝ}
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

open LX

theorem bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) (hp : LH.Body P)
    (hr : 0≤R) (htest : LH.Summand K P R) :
    |response s u v U P| ≤ LH.length K P := by
  have hlim := (limit_view hs h ht hp).abs
  obtain ⟨hf,hm,ha,hb,hδ,hK,hv,hd,hu,ht⟩ := ht
  have hl := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at hl
  have hx (Q) (hQ : LH.Body Q) := at_second ha hb hK hu ht hd hδ hl hQ
  by_contra! h'
  obtain ⟨b,h₁,h₂⟩ := exists_between h'
  obtain ⟨j,h₃,h₄,h₅⟩ := ((hlim.eventually_const_lt h₂).and
    ((limit_upper (Z:=Z) hs h hf hm hK hv hx hp hr htest h₁).and
    (hf.eventually (near_cross (by decide) hs h)))).exists
  have he : 0<LH.span s u v (F j) := sub_pos.mpr (LA.w_strict h₅.2.1 h.lo h.hi)
  change b < |view s u v F m Z j P| at h₃
  rw [view,abs_div,abs_of_pos (mul_pos (hδ j) he)] at h₃
  exact (lt_asymm h₃ h₄)

theorem energy (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) {a : ℝ} (ha : |a|=1) :
    Data (atTop : Filter ℕ) K (fun _ Q => a*response s u v U Q) := by
  have ha' := ht.2.2.1
  have hb' := ht.2.2.2.1
  have hk := ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  refine ⟨LH.body hk,hv,?_,?_,?_⟩
  · intro P Q hP hQ
    have he : response s u v U (P+Q)=response s u v U P+response s u v U Q := by
      apply tendsto_nhds_unique (limit_view hs h ht (hP.add hQ))
      refine ((limit_view hs h ht hP).add (limit_view hs h ht hQ)).congr'
        (Eventually.of_forall fun i => ?_)
      simp only [view,m_add (LH.body (ha' i)) hP hQ,m_add (LH.body (hb' i)) hP hQ]
      ring
    exact Eventually.of_forall fun _ => by rw [he,mul_add]
  · intro Q hQ t ht'
    have he : response s u v U (t • Q)=t*response s u v U Q := by
      apply tendsto_nhds_unique (limit_view hs h ht (hQ.smul t))
      refine ((limit_view hs h ht hQ).const_mul t).congr' (Eventually.of_forall fun i => ?_)
      simp only [view,m_scale (LH.body (ha' i)) hQ ht',m_scale (LH.body (hb' i)) hQ ht']
      ring
    exact Eventually.of_forall fun _ => by rw [he,mul_left_comm]
  intro Q hQ R hR htest b hb
  exact Eventually.of_forall fun _ => by
    rw [abs_mul,ha,one_mul]
    exact (bound hs h ht hQ hR htest).trans_lt hb

end Planar.OC
