import YJTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YJ
open Dimension ND NP NJ OP OQ BL HG QC YH
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n}

theorem joint_le (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) (b : ℝ) (x : Space n) :
    joint s K F ≤ fitScore s K F b x := by
  refine csInf_le ⟨QC.best K F * price n s 0,?_⟩ ⟨b,x,rfl⟩
  rintro _ ⟨b,x,rfl⟩
  exact (mul_le_mul_of_nonneg_right (h.best_le b x)
    (price_pos h.pos hs zero_mem).le).trans (fit_lower h hs b x)

theorem joint_lower (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) :
    QC.best K F * price n s 0 ≤ joint s K F := by
  refine le_csInf ⟨_,0,0,rfl⟩ ?_
  rintro _ ⟨b,x,rfl⟩
  exact (mul_le_mul_of_nonneg_right (h.best_le b x)
    (price_pos h.pos hs zero_mem).le).trans (fit_lower h hs b x)

theorem gain_limit (h : Motion K S H d F) (s c : ℝ) {B : ℕ → ℝ} {X : ℕ → Space n}
    (hb : Tendsto B atTop (𝓝 b))
    (ht : Tendsto (fun i => QC.cost K F (B i) (X i)) atTop (𝓝 (QC.cost K F b x))) :
    Tendsto (fun i => gain n s c (posMass K F (B i) (X i)) (negMass K F (B i) (X i)))
      atTop (𝓝 (gain n s c (posMass K F b x) (negMass K F b x))) := by
  have hh := (hb.const_mul (volume.real K*n)).const_sub (∫ ω, power K ω*F ω ∂σ n)
  simp only [gain,(masses h _ _).1,(masses h _ _).2]
  exact (((ht.add hh).div_const _).mul_const _).add (((ht.sub hh).div_const _).mul_const _)

variable [Nontrivial (Space n)]

theorem minimizing (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) (B : ℕ → ℝ) (X : ℕ → Space n)
    (ht : Tendsto (fun i => fitScore s K F (B i) (X i)) atTop (𝓝 (joint s K F))) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (z : Space n), StrictMono p ∧
      Tendsto (B ∘ p) atTop (𝓝 β) ∧ Tendsto (X ∘ p) atTop (𝓝 z) ∧
      Tendsto (fun i => QC.cost K F (B (p i)) (X (p i))) atTop (𝓝 (QC.cost K F β z)) ∧
      fitScore s K F β z = joint s K F := by
  have hp := price_pos h.pos hs zero_mem
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (lt_add_one _))
  let r := fun i => N+i
  have hr : StrictMono r := fun _ _ he => Nat.add_lt_add_left he N
  have hu (i) : QC.cost K F (B (r i)) (X (r i)) ≤ (joint s K F+1)/price n s 0 :=
    (le_div_iff₀ hp).mpr ((fit_lower h hs _ _).trans (hN _ (Nat.le_add_right N i)).le)
  obtain ⟨p,β,z,hp',hb,hx,hc⟩ := cost_compact h (B ∘ r) (X ∘ r) hu
  refine ⟨r ∘ p,β,z,hr.comp hp',hb,hx,hc,le_antisymm ?_ (joint_le h hs _ _)⟩
  obtain ⟨c,hd,he⟩ := balance_exists h.pos hs (plus_nn (σ n) (residual K F β z))
    (minus_nn (σ n) (residual K F β z))
  rw [fitScore,posMass,negMass,score_eq h.pos hs (plus_nn _ _) (minus_nn _ _) hd he]
  exact le_of_tendsto_of_tendsto (gain_limit h s c (X:=X ∘ r ∘ p) hb hc)
    (ht.comp (hr.comp hp').tendsto_atTop)
    (Eventually.of_forall fun _ => le_score h.pos hs (plus_nn _ _) (minus_nn _ _) hd)

theorem attained (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) :
    ∃ b x, fitScore s K F b x = joint s K F := by
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (i) : ∃ b x, fitScore s K F b x < joint s K F+e i := by
    obtain ⟨_,⟨b,x,rfl⟩,hg⟩ := exists_lt_of_csInf_lt
      (s:={v | ∃ b x, v=fitScore s K F b x}) ⟨_,0,0,rfl⟩
      (lt_add_of_pos_right (joint s K F) (by unfold e;positivity : 0<e i))
    exact ⟨_,_,hg⟩
  choose B X hh using hu
  have ht := tendsto_const_nhds (x:=joint s K F) |>.add he
  rw [add_zero] at ht
  obtain ⟨_,b,x,_,_,_,_,hg⟩ := minimizing h hs B X
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => joint_le h hs _ _) (fun _ => (hh _).le))
  exact ⟨b,x,hg⟩
end Planar.YJ
