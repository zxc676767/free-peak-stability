import JDPolar
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data
variable (D : Data μ E) (p : ℕ → C(E,ℝ)) (δ : ℕ → ℝ) (M en : ℝ)

/-- M=2C/r. The comparison fields are in L¹, and en is the energy.
Only recovery of each fixed nonnegative multiple is needed. -/
structure Geometry : Prop where
  pos : 0 < M
  energy : en ∈ Icc (0:ℝ) 1
  scales : ∀ j, 0 < δ j
  approx : ∀ b > M*Real.sqrt en, ∃ w : Lp ℝ 1 μ, ‖D.U-w‖ < b ∧
    ∀ c : ℝ, 0 ≤ c → ∃ v : ℕ → Lp ℝ 1 μ,
      (∀ᶠ j in atTop, v j ∈ D.comparisons (p j) (δ j)) ∧ Tendsto v atTop (𝓝 (c • w))

def Equality := ∃ (l : ℕ → Test Ω) (a : ℕ → ℝ), (∀ j, D.Valid (l j) (a j)) ∧
    Tendsto (fun j => (l j).eval μ D.U) atTop (𝓝 M) ∧
    Tendsto (fun j => D.slack (p j) (δ j) (l j) (a j)) atTop (𝓝 0)

namespace Geometry
variable {D : Data μ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ} {M en : ℝ}

variable (G : D.Geometry p δ M en)
include G

theorem upper {b : ℝ} (hb : M*Real.sqrt en < b) :
    ∀ᶠ j in atTop, D.I (p j) (δ j) < b := by
  obtain ⟨w,hw,h⟩ := G.approx b hb
  obtain ⟨v,hv,hv'⟩ := h 1 zero_le_one
  rw [one_smul] at hv'
  have ht := (tendsto_const_nhds (x:=D.U) |>.sub hv').norm
  filter_upwards [hv,ht.eventually (gt_mem_nhds hw)] with j hj hj'
  exact lt_of_le_of_lt (D.le_cost _ _ hj) hj'

theorem coarse {b : ℝ} (hb : M < b) :
    ∀ᶠ j in atTop, D.I (p j) (δ j) < b := by
  have h : Real.sqrt en ≤ 1 := Real.sqrt_le_one.mpr G.energy.2
  exact G.upper (lt_of_le_of_lt (mul_le_of_le_one_right G.pos.le h) hb)

theorem energy_full (h : Tendsto (fun j => D.I (p j) (δ j)) atTop (𝓝 M)) : en = 1 := by
  refine le_antisymm G.energy.2 (le_of_not_gt fun he => ?_)
  have hs : M*Real.sqrt en < M :=
    mul_lt_of_lt_one_right G.pos (by simpa using Real.sqrt_lt_sqrt G.energy.1 he)
  obtain ⟨b,h₁,h₂⟩ := exists_between hs
  obtain ⟨j,hj,hj'⟩ := ((G.upper h₁).and (h.eventually (lt_mem_nhds h₂))).exists
  exact not_lt_of_ge hj.le hj'

theorem exact_iff [IsFiniteMeasure μ] :
    (Tendsto (fun j => D.I (p j) (δ j)) atTop (𝓝 M)) ↔ D.Equality p δ M := by
  constructor
  · intro h
    choose l a hl ha using fun j => D.strong (p j) (δ j) (G.scales j)
    have hm (j : ℕ) (v : Lp ℝ 1 μ) (hv : v ∈ D.comparisons (p j) (δ j)) :
        (l j).eval μ v ≤ (l j).eval μ D.U - D.I (p j) (δ j) := by
      rw [← ha j,score,sub_sub_cancel]
      apply (le_div_iff₀ D.pos).mpr
      rw [mul_comm]
      exact (D.slack_max _ _ _ _ (G.scales j) (hl j)).2 ⟨v,hv,rfl⟩
    have ht : Tendsto (fun j => (l j).eval μ D.U) atTop (𝓝 M) := by
      rw [tendsto_order]
      constructor
      · intro b hb
        obtain ⟨w,_,hw⟩ := G.approx _ (lt_add_one (M*Real.sqrt en))
        obtain ⟨v,hv,hv'⟩ := hw 0 le_rfl
        rw [zero_smul] at hv'
        have ht := h.sub hv'.norm
        rw [norm_zero,sub_zero] at ht
        filter_upwards [hv,ht.eventually (lt_mem_nhds hb)] with j hj hj'
        change b < D.I (p j) (δ j)-‖v j‖ at hj'
        linarith [hm j _ hj,(abs_le.mp ((l j).bound (v j))).1]
      · intro b hb
        have hs : M * Real.sqrt en < b :=
          lt_of_le_of_lt (mul_le_of_le_one_right G.pos.le
            (Real.sqrt_le_one.mpr G.energy.2)) hb
        obtain ⟨w,hw,hrec⟩ := G.approx b hs
        let c := (‖D.U‖+1)/(b-‖D.U-w‖)
        have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr hw)
        obtain ⟨v,hv,hv'⟩ := hrec c hc.le
        filter_upwards [hv,(hv'.sub_const (c • w)).norm.eventually
          (gt_mem_nhds (by simp : ‖c • w-c • w‖ < (1:ℝ)))] with j hj hj'
        have hvb := hm j _ hj
        have he := (l j).bound (v j-c • w)
        rw [map_sub,map_smul,smul_eq_mul] at he
        have hd : c*(l j).eval μ w < ‖D.U‖+1 := by
          change ‖v j-c • w‖ < (1:ℝ) at hj'
          linarith [(abs_le.mp he).1,(l j).le D.U,D.nn (p j) (δ j)]
        have hw' : (l j).eval μ w < b-‖D.U-w‖ := by
          apply lt_of_mul_lt_mul_left _ hc.le
          exact hd.trans_eq (div_mul_cancel₀ _ (sub_pos.mpr hw).ne').symm
        have hx := (l j).le (D.U-w)
        rw [map_sub] at hx
        linarith
    refine ⟨l,a,hl,ht,?_⟩
    have H := (ht.sub h).const_mul D.r
    rw [sub_self,mul_zero] at H
    refine H.congr' (Eventually.of_forall fun j => ?_)
    rw [← ha j,score,sub_sub_cancel,mul_div_cancel₀ _ D.pos.ne']
  · rintro ⟨l,a,hl,ht,hs⟩
    have h := ht.sub (hs.div_const D.r)
    rw [zero_div,sub_zero] at h
    rw [tendsto_order]
    refine ⟨fun b hb => ?_,fun b hb => G.coarse hb⟩
    filter_upwards [h.eventually (lt_mem_nhds hb)] with j hj
    exact lt_of_lt_of_le hj (D.weak _ _ _ _ (G.scales j) (hl j))

end Geometry
end Data
end Planar.JD

