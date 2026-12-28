import OPRates
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem left_rate
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : 0<y) (hy' : y<u) :
    Lower (fun j => rate s u v (F j) y) (amplitude m s u v*cap s u v y*E) := by
  have hn : 0<m+2 := by omega
  intro a ha
  let φ := fun x => amplitude m s u v*((T s u-T s y)*(T s v-T s x)/T s x)*E
  have hp := T_pos s h.lo
  have hφ : ContinuousAt φ u := by
    have ht := (T_continuous s).continuousAt (x:=u)
    exact (continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.sub ht)).div ht hp.ne')).mul continuousAt_const
  have h₁ : ∀ᶠ x in 𝓝[>] u, a<φ x :=
    hφ.continuousWithinAt.tendsto.eventually_const_lt (by
      rw [cap,if_pos hy'] at ha;exact ha)
  have h₂ : ∀ᶠ x in 𝓝[>] u, u<x := self_mem_nhdsWithin
  have h₃ : ∀ᶠ x in 𝓝[>] u, x<v := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.hi)
  obtain ⟨x,hx,hx'⟩ := (h₁.and (h₂.and h₃)).exists
  have hd := sub_pos.mpr (T_strict s hx'.1)
  have ht := sub_pos.mpr (T_strict s hy')
  have h₄ := (middle_rate hs h hf he hal hE hx').scale tendsto_const_nhds (div_pos ht hd)
  have hex : (T s u-T s y)/(T s x-T s u)*(amplitude m s u v*cap s u v x*E)=φ x := by
    rw [cap_between (Ioo_subset_Icc_self hx')]
    have h₀ := T_pos s (h.lo.trans hx'.1)
    unfold φ
    field_simp
    ring
  rw [hex] at h₄
  filter_upwards [h₄ a hx,hf.eventually (near_data _ _),hf.eventually (near_cross hn hs h)]
    with j hj hj' hu
  exact hj.trans_le (left_slant hj'.2 hu.2.2 hy hy' hx')

theorem right_rate
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : v<y) :
    Lower (fun j => rate s u v (F j) y) (amplitude m s u v*cap s u v y*E) := by
  have hn : 0<m+2 := by omega
  intro a ha
  let φ := fun x => amplitude m s u v*((T s y-T s v)*(T s x-T s u)/T s x)*E
  have hp := T_pos s (h.lo.trans h.hi)
  have hφ : ContinuousAt φ v := by
    have ht := (T_continuous s).continuousAt (x:=v)
    exact (continuousAt_const.mul ((continuousAt_const.mul
      (ht.sub continuousAt_const)).div ht hp.ne')).mul continuousAt_const
  have h₁ : ∀ᶠ x in 𝓝[<] v, a<φ x :=
    hφ.continuousWithinAt.tendsto.eventually_const_lt (by
      rw [cap,if_neg (not_lt.mpr (h.hi.trans hy).le),if_pos hy] at ha;exact ha)
  have h₂ : ∀ᶠ x in 𝓝[<] v, u<x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.hi)
  have h₃ : ∀ᶠ x in 𝓝[<] v, x<v := self_mem_nhdsWithin
  obtain ⟨x,hx,hx'⟩ := (h₁.and (h₂.and h₃)).exists
  have hd := sub_pos.mpr (T_strict s hx'.2)
  have ht := sub_pos.mpr (T_strict s hy)
  have h₄ := (middle_rate hs h hf he hal hE hx').scale tendsto_const_nhds (div_pos ht hd)
  have hex : (T s y-T s v)/(T s v-T s x)*(amplitude m s u v*cap s u v x*E)=φ x := by
    rw [cap_between (Ioo_subset_Icc_self hx')]
    have h₀ := T_pos s (h.lo.trans hx'.1)
    unfold φ
    field_simp
    ring
  rw [hex] at h₄
  filter_upwards [h₄ a hx,hf.eventually (near_data _ _),hf.eventually (near_cross hn hs h)]
    with j hj hj' hu
  exact hj.trans_le (right_slant hj'.2 hu.2.2 hy hx')

end Planar.OP
