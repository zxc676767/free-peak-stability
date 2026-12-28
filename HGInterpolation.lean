import HGNormalize

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

theorem middle_mix (hf : Law s f) (hc : 0 ≤ c) (k : ℝ) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (ht : t ∈ BP.interval s)
    (hab : a<b) (hat : a≤t) (htb : t≤b) :
    body s f k c z b ∩ body s f k c z a ⊆ body s f k c z t := by
  intro x hx
  have hp := sub_pos.mpr hab
  have h₁ : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr hat) hp.le
  have h₂ : (t-a)/(b-a) ≤ 1 := (div_le_one hp).mpr (by linarith only [htb])
  have h₃ : (t-a)/(b-a)*b+(1-(t-a)/(b-a))*a=t := by field_simp;ring
  have hm := body_mix hf hc k z hb ha ht h₁ h₂ h₃ x hx.1 x hx.2
  rwa [← add_smul,add_sub_cancel,one_smul] at hm

theorem inner_mix (hf : Law s f) (hc : 0 ≤ c) (k : ℝ) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (ht : t ∈ BP.interval s)
    (hab : a<b) (hta : t<a) :
    let r := (b-a)/(b-t)*(t+c)/(a+c)
    ∀ x ∈ body s f k c z t, ∀ y ∈ body s f k c z b,
      r • x+(1-r) • y ∈ body s f k c z a := by
  have hp := sub_pos.mpr (hta.trans hab)
  have h₁ : 0 ≤ (b-a)/(b-t) := div_nonneg (sub_pos.mpr hab).le hp.le
  have h₂ : (b-a)/(b-t) ≤ 1 := (div_le_one hp).mpr (by linarith only [hta])
  have h₃ : (b-a)/(b-t)*t+(1-(b-a)/(b-t))*b=a := by field_simp;ring
  exact body_mix hf hc k z ht hb ha h₁ h₂ h₃

theorem outer_mix (hf : Law s f) (hc : 0 ≤ c) (k : ℝ) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (ht : t ∈ BP.interval s)
    (hab : a<b) (hbt : b<t) :
    let r := (b-a)/(t-a)*(t+c)/(b+c)
    ∀ x ∈ body s f k c z t, ∀ y ∈ body s f k c z a,
      r • x+(1-r) • y ∈ body s f k c z b := by
  have hp := sub_pos.mpr (hab.trans hbt)
  have h₁ : 0 ≤ (b-a)/(t-a) := div_nonneg (sub_pos.mpr hab).le hp.le
  have h₂ : (b-a)/(t-a) ≤ 1 := (div_le_one hp).mpr (by linarith only [hbt])
  have h₃ : (b-a)/(t-a)*t+(1-(b-a)/(t-a))*a=b := by field_simp;ring
  exact body_mix hf hc k z ht ha hb h₁ h₂ h₃

end Planar.HG
