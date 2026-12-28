import BETBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BET
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

theorem signed_parts (hk : 0≤k) (x : ℝ) :
    max (x-k) 0 + max (-x-k) 0 = excess k x := by
  rcases le_total x 0 with h|h
  · rw [excess,abs_of_nonpos h,max_eq_right (sub_nonpos.mpr (h.trans hk)),zero_add]
  rw [excess,abs_of_nonneg h,max_eq_right
    (sub_nonpos.mpr ((neg_nonpos.mpr h).trans hk)),add_zero]

theorem tail_eq (ht : BDN.Stage K X Y) (hi : 0∈interior K) (hk : 0<k)
    {C D U W : Set (Space (m+2))} (hc : PR.Solid C) (hd : PR.Solid D)
    (hu : PR.Solid U) (hw : PR.Solid W)
    (hp : ∀ p, supVal C p-supVal D p = max (supVal Y p-supVal X p-k*supVal K p) 0)
    (hn : ∀ p, supVal U p-supVal W p = max (supVal X p-supVal Y p-k*supVal K p) 0) :
    BBC.M K D C + BBC.M K W U = tail K (BBC.trace K X Y) k := by
  have h₁ := avg_int ht.body hi (BBC.square ht.body hi hd hc)
  have h₂ := avg_int ht.body hi (BBC.square ht.body hi hw hu)
  rw [BBC.M,BBC.M,BBC.first_integral ht.body hi hd hc,BBC.first_integral ht.body hi hw hu,
    ht.unit,mul_one,← add_div,← integral_add h₁ h₂,tail,avg,OR.average]
  congr 1
  apply integral_congr_ae
  filter_upwards [sphere_touch ht.body hi] with ω hω
  simp only [BBC.trace,hp,hn,hω.support,mul_one,←mul_add]
  rw [←signed_parts hk.le,neg_sub]

def capEnergy (K X Y : Set (Space (m+2))) (k : ℝ) :=
  let T := tail K (BBC.trace K X Y) k
  OQ.Q K X Y + 2*(k+|BBC.M K X Y|+T)*T

/-- The clipped velocity and both positive and negative discarded parts
use the original moving base. Their total first variation is exactly
the weighted tail of its angular reading. -/
theorem clip (ht : BDN.Stage K X Y) (hi : 0∈interior K) (hk : 0<k) :
    ∃ C D U V W : Set (Space (m+2)),
      PR.Solid C ∧ PR.Solid D ∧ PR.Solid U ∧ PR.Solid V ∧ PR.Solid W ∧
      (∀ p, supVal U p-supVal V p =
        max (min (supVal Y p-supVal X p) (k*supVal K p)) (-(k*supVal K p))) ∧
      (∀ p, supVal C p-supVal D p = max (supVal Y p-supVal X p-k*supVal K p) 0) ∧
      (∀ p, supVal U p-supVal W p = max (supVal X p-supVal Y p-k*supVal K p) 0) ∧
      0≤BBC.M K D C ∧ 0≤BBC.M K W U ∧
      BBC.M K D C + BBC.M K W U = tail K (BBC.trace K X Y) k ∧
      OQ.Q K V U ≤ capEnergy K X Y k := by
  obtain ⟨C,D,U,V,W,hc,hd,hu,hv,hw,hf,hp,hn,h₁,h₂,_,hq⟩ :=
    BBC.truncate ht.body (interior_subset hi) ht.left ht.right hk
  have he := tail_eq ht hi hk hc hd hu hw hp hn
  rw [he] at hq
  exact ⟨C,D,U,V,W,hc,hd,hu,hv,hw,hf,hp,hn,h₁,h₂,he,hq⟩

end Planar.BET
