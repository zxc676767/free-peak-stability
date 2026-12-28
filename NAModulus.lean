import NAZero
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}


def envelope (n : ℕ) (s u v ε : ℝ) :=
  sSup {z : ℝ | ∃ f : Space n → ℝ, Law s f ∧ V.errorV s f ≤ ε ∧ read s u v f = z}

theorem sup_close {ι : Type} {H : ι → Prop} (he : ∃ i, H i)
    {F G : ι → ℝ} {b d : ℝ} (hb : ∀ i, H i → G i ≤ b)
    (hd : ∀ i, H i → |F i-G i| ≤ d) :
    |sSup {x | ∃ i, H i ∧ F i=x} - sSup {x | ∃ i, H i ∧ G i=x}| ≤ d := by
  obtain ⟨i,hi⟩ := he
  let A := {x | ∃ i, H i ∧ F i=x}
  let B := {x | ∃ i, H i ∧ G i=x}
  have ha : BddAbove A := by
    refine ⟨b+d,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    linarith only [hb j hj,(abs_le.mp (hd j hj)).2]
  have hb' : BddAbove B := by
    refine ⟨b,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact hb j hj
  have l : sSup B ≤ sSup A+d := by
    refine csSup_le ⟨_,i,hi,rfl⟩ ?_
    rintro _ ⟨j,hj,rfl⟩
    linarith only [(abs_le.mp (hd j hj)).1,le_csSup ha (show F j ∈ A from ⟨j,hj,rfl⟩)]
  have r : sSup A ≤ sSup B+d := by
    refine csSup_le ⟨_,i,hi,rfl⟩ ?_
    rintro _ ⟨j,hj,rfl⟩
    linarith only [(abs_le.mp (hd j hj)).2,le_csSup hb' (show G j ∈ B from ⟨j,hj,rfl⟩)]
  change |sSup A - sSup B| ≤ d
  rw [abs_le]
  constructor <;> linarith

theorem modulus_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∃ ρ>0, ∀ ε ∈ Ico (0:ℝ) ρ,
      |envelope n s u v ε - FP.modulus n s ε| ≤ C * ε := by
  obtain ⟨C,hC,ρ,hρ,he⟩ := local_bound hn hs h
  obtain ⟨g,hg,_,hm,_⟩ := (BL.endpoints hn hs one_pos).2
  have hz : V.errorV s g=0 := sub_eq_zero.mpr ((hg.var_sharp hn hs).2.mpr hm).symm
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro ε hε
  unfold envelope FP.modulus
  simp only [←and_assoc]
  exact sup_close (H:=fun f : Space n → ℝ => Law s f ∧ V.errorV s f ≤ ε)
    (F:=read s u v) (G:=FP.dist s)
    ⟨g,hg,hz.le.trans hε.1⟩ (fun _ hf => JGTV.dist_le_one hf.1 hn hs)
    (fun f hf => (he f hf.1 (hf.2.trans_lt hε.2)).1.trans (mul_le_mul_of_nonneg_left hf.2 hC.le))

theorem scale_difference {ι : Type} {l : Filter ι} {F G ε : ι → ℝ}
    (hp : ∀ᶠ j in l, 0<ε j) (he : Tendsto ε l (𝓝 0))
    (h : ∃ C>0, ∀ᶠ j in l, |F j-G j| ≤ C*ε j) :
    Tendsto (fun j => F j/Real.sqrt (ε j) - G j/Real.sqrt (ε j)) l (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h
  have ht := he.sqrt.const_mul C
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hp,hc] with j hj h'
  rw [Real.norm_eq_abs,←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr hj),
    div_le_iff₀ (Real.sqrt_pos.mpr hj),mul_assoc,Real.mul_self_sqrt hj.le]
  exact h'

theorem scale_iff {ι : Type} {l : Filter ι} {F G : ι → ℝ} {b : ℝ}
    (h : Tendsto (fun j => F j - G j) l (𝓝 0)) :
    Tendsto F l (𝓝 b) ↔ Tendsto G l (𝓝 b) := by
  constructor
  · intro hf
    simpa using hf.sub h
  · intro hg
    simpa using h.add hg
end Planar.NA
