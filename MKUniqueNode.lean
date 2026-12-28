import MTCommon

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S u v : ℝ → ℝ} {A B : Finset ℝ} {x α β γ δ : ℝ} {j k : ℕ} {b c : Bool}

/-- The midpoint second difference recovers each atom at every sufficiently small scale. -/
theorem midpoint_atoms (A : Finset ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    2*(∑ a ∈ A,u a * min x a) - (∑ a ∈ A,u a * min (x-h) a) -
      (∑ a ∈ A,u a * min (x+h) a) = (if x ∈ A then u x else 0)*h := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha, Finset.mem_insert]
    rcases lt_trichotomy a x with hax|hax|hax
    · filter_upwards [ih,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (sub_pos.mpr hax))] with h hh hp hb
      have h₀ : 0 < h := hp
      have h₁ : h < x-a := hb
      rw [min_eq_right hax.le,min_eq_right (show a ≤ x-h by linarith),
        min_eq_right (show a ≤ x+h by linarith)]
      simp only [hax.ne',false_or]
      linarith only [hh]
    · subst a
      filter_upwards [ih,self_mem_nhdsWithin] with h hh hp
      have h₀ : 0 < h := hp
      rw [if_neg ha] at hh
      rw [min_self,min_eq_left (sub_le_self _ h₀.le),min_eq_right (le_add_of_nonneg_right h₀.le),
        if_pos (Or.inl rfl)]
      linarith only [hh]
    · filter_upwards [ih,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (sub_pos.mpr hax))] with h hh hp hb
      have h₀ : 0 < h := hp
      have h₁ : h < a-x := hb
      rw [min_eq_left hax.le,min_eq_left (show x-h ≤ a by linarith),
        min_eq_left (show x+h ≤ a by linarith)]
      simp only [hax.ne,false_or]
      linarith only [hh]

theorem midpoint_profile (hd : Dom I) (hx : x ∈ I)
    (he : ∀ t ∈ I, R t = α + β*t + ∑ a ∈ A, u a * min t a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2*R x - R (x-h) - R (x+h) =
      (if x ∈ A then u x else 0)*h := by
  have h₁ : Tendsto (fun h : ℝ => x-h) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))
  have h₂ : Tendsto (fun h : ℝ => x+h) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))
  filter_upwards [midpoint_atoms A u x,h₁ (hd.isOpen.mem_nhds hx),
    h₂ (hd.isOpen.mem_nhds hx)] with h hh hl hr
  rw [he x hx,he (x-h) hl,he (x+h) hr]
  linarith only [hh]


/-- Equality on the open interval forces coincidence of both affine coefficients,
the knot sets and every positive weight. -/
theorem Spline.unique_data (hd : Dom I)
    (ha : ∀ a ∈ A, a ∈ I ∧ 0 < u a)
    (hb : ∀ a ∈ B, a ∈ I ∧ 0 < v a)
    (he : ∀ t ∈ I, R t = α + β*t + ∑ a ∈ A, u a * min t a)
    (hf : ∀ t ∈ I, R t = γ + δ*t + ∑ a ∈ B, v a * min t a) :
    α = γ ∧ β = δ ∧ A = B ∧ ∀ a ∈ A, u a = v a := by
  have hnodes (x : ℝ) (hx : x ∈ I) :
      (if x ∈ A then u x else 0) = (if x ∈ B then v x else 0) := by
    obtain ⟨h,⟨h₁,h₂⟩,hp⟩ := (((midpoint_profile hd hx he).and
      (midpoint_profile hd hx hf)).and self_mem_nhdsWithin).exists
    exact mul_right_cancel₀ (show 0 < h from hp).ne' (h₁.symm.trans h₂)
  have heq : A = B := by
    ext x
    constructor
    · intro hx
      by_contra hr
      have he' := hnodes x (ha _ hx).1
      rw [if_pos hx,if_neg hr] at he'
      exact (ha _ hx).2.ne' he'
    · intro hx
      by_contra hr
      have he' := hnodes x (hb _ hx).1
      rw [if_neg hr,if_pos hx] at he'
      exact (hb _ hx).2.ne he'
  subst B
  have hu : ∀ x ∈ A, u x = v x := by
    intro x hx
    simpa only [if_pos hx] using hnodes x (ha _ hx).1
  have hl (x : ℝ) (hx : x ∈ I) : α + β*x = γ + δ*x := by
    have he' := (he _ hx).symm.trans (hf _ hx)
    rw [Finset.sum_congr rfl (fun a ha' => congrArg (fun w => w * min x a) (hu _ ha'))] at he'
    exact add_right_cancel he'
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨y,hy,hxy⟩ := hd.lt hx
  have hβ : β = δ := by
    apply mul_right_cancel₀ (sub_pos.mpr hxy).ne'
    linarith only [hl _ hx,hl _ hy]
  subst δ
  exact ⟨add_right_cancel (hl _ hx),rfl,rfl,hu⟩

theorem Spline.unique (hd : Dom I) (h : Spline I R j b) (h' : Spline I R k c) :
    j = k ∧ b = c := by
  obtain ⟨α,β,A,u,_,_,ha,he,hj,hb,_⟩ := h
  obtain ⟨γ,δ,B,v,_,_,ha',he',hk,hc,_⟩ := h'
  obtain ⟨rfl,rfl,rfl,_⟩ := Spline.unique_data hd ha ha' he he'
  exact ⟨hj.trans hk.symm,by have e := hb.trans hc.symm; cases b <;> cases c <;> simp_all⟩

theorem Spline.unique_on (hd : Dom I) (h : Spline I R j b) (h' : Spline I S k c)
    (hRS : EqOn R S I) : j = k ∧ b = c := by
  obtain ⟨γ,δ,B,v,hγ,hδ,ha',he',hk,hc,hk'⟩ := h'
  exact Spline.unique hd h ⟨γ,δ,B,v,hγ,hδ,ha',fun _ ht =>
    (hRS ht).trans (he' _ ht),hk,hc,hk'⟩

end Planar.MT

