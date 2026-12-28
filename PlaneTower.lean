import PlaneShape
import Plus

/-! Construction of a planar shape from nested closed levels. Boundary
centers and levels of zero area are allowed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry

structure Tower (S : ℝ → Set Plane) : Prop where
  base : Body (S 0)
  top : (S 1).Nonempty
  closed : ∀ t ∈ Icc (0:ℝ) 1, IsClosed (S t)
  fibre : ∀ x, IsCompact {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ S t}
  nest : AntitoneOn S (Icc (0:ℝ) 1)
  mix : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a+b = 1 → Mix a b (S t) (S u) (S (a*t+b*u))

def roof (S : ℝ → Set Plane) (x : Plane) : ℝ :=
  sSup (insert 0 {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ S t})

namespace Tower
variable {S : ℝ → Set Plane} (h : Tower S)
include h

theorem roof_range (x : Plane) :
    roof S x = 0 ∨ (roof S x ∈ Icc (0:ℝ) 1 ∧ x ∈ S (roof S x)) :=
  ((h.fibre x).insert (0:ℝ)).sSup_mem ⟨0,mem_insert _ _⟩

theorem roof_mem (x : Plane) : roof S x ∈ Icc (0:ℝ) 1 := by
  rcases h.roof_range x with hx|hx
  · rw [hx]; exact left_mem_Icc.mpr zero_le_one
  exact hx.1

theorem roof_self {x : Plane} (hx : x ∈ positive (roof S)) : x ∈ S (roof S x) :=
  ((h.roof_range x).resolve_left (show 0 < roof S x from hx).ne').2

theorem roof_ge {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Plane} (hx : x ∈ S t) :
    t ≤ roof S x :=
  le_csSup ((h.fibre x).insert (0:ℝ)).bddAbove (Or.inr ⟨ht,hx⟩)

theorem levels {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : level (roof S) t = S t := by
  ext x
  change t ≤ roof S x ↔ x ∈ S t
  constructor
  · intro hx
    exact h.nest ⟨ht.1.le,ht.2⟩ (h.roof_mem x) hx (h.roof_self (ht.1.trans_le hx))
  exact fun hx => h.roof_ge ⟨ht.1.le,ht.2⟩ hx

theorem usc : UpperSemicontinuous (roof S) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  change IsClosed (level (roof S) t)
  by_cases ht : t ≤ 0
  · have e : level (roof S) t = univ :=
      eq_univ_of_forall (fun x => ht.trans (h.roof_mem x).1)
    rw [e]
    exact isClosed_univ
  by_cases ht' : t ≤ 1
  · rw [h.levels ⟨lt_of_not_ge ht,ht'⟩]
    exact h.closed _ ⟨(lt_of_not_ge ht).le,ht'⟩
  have e : level (roof S) t = ∅ :=
    eq_empty_of_forall_not_mem (fun x hx => ht' (le_trans hx (h.roof_mem x).2))
  rw [e]
  exact isClosed_empty

theorem support : closure (positive (roof S)) = S 0 := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx => h.nest (left_mem_Icc.mpr zero_le_one) (h.roof_mem x)
      (h.roof_mem x).1 (h.roof_self hx)) h.base.compact.isClosed
  intro x hx
  obtain ⟨z,hz⟩ := h.top
  let f := fun t : ℝ => (1-t) • x + t • z
  have hc : Continuous f := by unfold f; fun_prop
  have he : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    have he' : f 0 = x := by simp [f]
    simpa only [he'] using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  apply mem_closure_of_tendsto he
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  change 0 < t at ht
  have hm := h.mix 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
    (1-t) t (sub_nonneg.mpr ht'.le) ht.le (by ring) x hx z hz
  simp only [mul_zero,mul_one,zero_add] at hm
  exact ht.trans_le (h.roof_ge ⟨ht.le,ht'.le⟩ hm)

theorem concave : ConcaveOn ℝ (positive (roof S)) (roof S) := by
  have he (x : Plane) (hx : x ∈ positive (roof S)) (y : Plane) (hy : y ∈ positive (roof S))
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
      a*roof S x + b*roof S y ≤ roof S (a • x + b • y) := by
    have hm := h.mix _ (h.roof_mem x) _ (h.roof_mem y) a b ha hb hab x (h.roof_self hx)
      y (h.roof_self hy)
    exact h.roof_ge ((convex_Icc (0:ℝ) 1) (h.roof_mem x) (h.roof_mem y) ha hb hab) hm
  constructor
  · intro x hx y hy a b ha hb hab
    change 0 < roof S x at hx
    change 0 < roof S y at hy
    refine lt_of_lt_of_le ?_ (he x hx y hy a b ha hb hab)
    rcases ha.eq_or_lt with h₀|h₀
    · have h₁ : 0 < b := by linarith
      positivity
    · positivity
  exact fun x hx y hy a b ha hb hab => he x hx y hy a b ha hb hab

theorem shape : Shape (roof S) := by
  have hk : Body (closure (positive (roof S))) := h.support.symm ▸ h.base
  obtain ⟨x,hx⟩ := h.top
  exact ⟨fun y => (h.roof_mem y).1,fun y => (h.roof_mem y).2,
    ⟨x,le_antisymm (h.roof_mem x).2 (h.roof_ge (right_mem_Icc.mpr zero_le_one) hx)⟩,
    h.usc,h.concave,hk.compact,hk.pos⟩

end Tower

variable {K : Set Plane} {z : Plane} {r s a b p : ℝ} {D : ℝ → ℝ}

theorem dilate_fibre (hk : IsCompact K) (z x : Plane) {T : Set ℝ} (ht : IsCompact T)
    (hc : Continuous D) : IsCompact {t | t ∈ T ∧ x ∈ dilate K z (D t)} := by
  let F := fun u : ℝ × Plane => (u.1,hom z (D u.1) u.2)
  have hf : Continuous F := by unfold F hom; fun_prop
  have h : IsClosed ((fun t : ℝ => (t,x)) ⁻¹' (F '' (T ×ˢ K))) :=
    ((ht.prod hk).image hf).isClosed.preimage (by fun_prop)
  have he : (fun t : ℝ => (t,x)) ⁻¹' (F '' (T ×ˢ K)) =
      {t | t ∈ T ∧ x ∈ dilate K z (D t)} := by
    ext t
    constructor
    · rintro ⟨⟨u,y⟩,⟨hu,hy⟩,h⟩
      change (u,hom z (D u) y) = (t,x) at h
      obtain ⟨rfl,he⟩ := Prod.mk.inj h
      exact ⟨hu,y,hy,he⟩
    · rintro ⟨hu,y,hy,he⟩
      exact ⟨(t,y),⟨hu,hy⟩,Prod.ext rfl he⟩
  rw [he] at h
  exact ht.of_isClosed_subset h (fun _ hu => hu.1)

theorem dilate_mix (hk : Convex ℝ K) (hz : z ∈ K) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Mix a b (dilate K z r) (dilate K z s) (dilate K z (a*r+b*s)) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have har := mul_nonneg ha hr
  have hbs := mul_nonneg hb hs
  rcases (add_nonneg har hbs).eq_or_lt with h|h
  · have h₀ : a*r = 0 := by linarith
    have h₁ : b*s = 0 := by linarith
    refine ⟨z,hz,?_⟩
    rw [hom_same]
    ext <;> simp [hom]
    · linear_combination -(x.1-z.1)*h₀ - (y.1-z.1)*h₁ - z.1*hab
    · linear_combination -(x.2-z.2)*h₀ - (y.2-z.2)*h₁ - z.2*hab
  · refine ⟨_,hk hx hy (div_nonneg har h.le) (div_nonneg hbs h.le)
      (by rw [← add_div,div_self h.ne']),?_⟩
    ext <;> simp only [hom,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      <;> field_simp
      <;> rw [show b = 1-a by linarith]
      <;> ring

theorem radial_tower (hk : Body K) (hz : z ∈ K) (hd : Radius D)
    (hc : Continuous D) (hm : AntitoneOn D (Icc (0:ℝ) 1)) :
    Tower (fun t => dilate K z (D t)) := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ D t :=
    hd.terminal.trans (hm ht (right_mem_Icc.mpr zero_le_one) ht.2)
  refine ⟨by rw [hd.initial,dilate_one]; exact hk,
    ⟨z,z,hz,hom_same z _⟩,fun _ _ => (dilate_compact hk.compact _ _).isClosed,
    fun x => dilate_fibre hk.compact z x isCompact_Icc hc,?_,?_⟩
  · intro t ht u hu htu
    exact dilate_mono hk.convex hz (hn u hu) (hm ht hu htu)
  · intro t ht u hu a b ha hb hab x hx y hy
    have h := hd.concave.2 ht hu ha hb hab
    simp only [smul_eq_mul] at h
    exact dilate_mono hk.convex hz
      (add_nonneg (mul_nonneg ha (hn t ht)) (mul_nonneg hb (hn u hu))) h
      (dilate_mix hk.convex hz (hn t ht) (hn u hu) ha hb hab x hx y hy)

theorem radial_radius (hk : Body K) (hz : z ∈ K) (hd : Radius D)
    (hc : Continuous D) (hm : AntitoneOn D (Icc (0:ℝ) 1)) :
    ∀ t ∈ Icc (0:ℝ) 1, radius (roof (fun u => dilate K z (D u))) t = D t := by
  intro t ht
  have h := radial_tower hk hz hd hc hm
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀,radius,if_pos rfl,hd.initial]
  rw [radius,if_neg h₀.ne',h.levels ⟨h₀,ht.2⟩,h.support,hd.initial,dilate_one,
    area_dilate,mul_div_cancel_right₀ _ hk.pos.ne',Real.sqrt_sq]
  exact hd.terminal.trans (hm ht (right_mem_Icc.mpr zero_le_one) ht.2)

theorem plus_antitone (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    Antitone (Dplus p b) := by
  intro t u htu
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left htu hp.1) _)
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right htu b) le_rfl)
      (div_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hb.2.le)))

theorem realize_plus_on (hk : Body K) (hz : z ∈ K)
    (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ g : Plane → ℝ, Shape g ∧ closure (positive g) = K ∧
      (∀ t ∈ Ioc (0:ℝ) 1, level g t = dilate K z (Dplus p b t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, radius g t = Dplus p b t) ∧ level g 1 = {z} := by
  have hd := Dplus_radius hp hb
  have hm := (plus_antitone hp hb).antitoneOn (s := Icc (0:ℝ) 1)
  have h := radial_tower hk hz hd (Dplus_continuous p b) hm
  refine ⟨_,h.shape,?_,fun _ ht => h.levels ht,radial_radius hk hz hd
    (Dplus_continuous p b) hm,?_⟩
  · rw [h.support,hd.initial,dilate_one]
  · rw [h.levels ⟨zero_lt_one,le_rfl⟩,Dplus_terminal p hb,dilate_zero hk.nonempty]

theorem unit_ball_body : Body (Metric.closedBall (0:Plane) 1) := by
  refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,?_⟩
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0:Plane) zero_lt_one).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem realize_plus (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ g : Plane → ℝ, Shape g ∧ ∀ t ∈ Icc (0:ℝ) 1, radius g t = Dplus p b t := by
  obtain ⟨g,h,_,_,hr,_⟩ := realize_plus_on unit_ball_body
    (Metric.mem_closedBall_self zero_le_one) hp hb
  exact ⟨g,h,hr⟩

end Planar.Geometry

