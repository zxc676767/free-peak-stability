import QCMin
import QDResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

variable [Nontrivial (Space n)] {p : ℕ → ℕ} {B₀ : ℝ}

theorem Motion.compact (h : Motion K S H d F) (hκ : ∀ j, 0<k j)
    (hb : ∀ᶠ j in atTop, delta (S j) (shell (H j) (Z j) (k j))/d j ≤ B₀) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun j => (k (p j)-1)/d (p j)) atTop (𝓝 β) ∧
      Tendsto (fun j => (d (p j))⁻¹ • Z (p j)) atTop (𝓝 x) ∧
      Tendsto (fun j => delta (S (p j)) (shell (H (p j)) (Z (p j)) (k (p j)))/d (p j))
        atTop (𝓝 (cost K F β x)) := by
  have he : ∀ᶠ j in atTop, delta (H j) (shell (H j) (Z j) (k j))/d j≤
      cost K F 0 0+1+B₀ := by
    filter_upwards [hb,h.base.eventually_lt_const (lt_add_one _)] with j hj hl
    rw [←delta_symm] at hl
    apply le_trans (div_le_div_of_nonneg_right
      (delta_triangle (h.right j).compact (h.left j).compact
        (QB.shell_body (h.right j) (hκ j) (Z j)).compact) (h.scale j).le)
    rw [add_div]
    exact add_le_add hl.le hj
  obtain ⟨p,β,x,hp,ha,hx⟩ :=
    QD.compact h.pos h.body h.interior h.right h.last h.scale h.small hκ he
  exact ⟨p,β,x,hp,ha,hx,(h.restrict hp).limit (k:=k ∘ p) (Z:=Z ∘ p) (fun _ => hκ _) ha hx⟩

omit [Nontrivial (Space n)] in
theorem below {r a : ℝ} (hh : fit A B r<a) :
    ∃ t : ℝ, ∃ z : Space n, 0<t ∧ delta A (shell B z t)/r < a := by
  obtain ⟨_,⟨t,z,ht,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (s:=trials A B r) ⟨_,1,0,one_pos,rfl⟩ hh
  exact ⟨t,z,ht,hl⟩

theorem Motion.optimum (h : Motion K S H d F) :
    Tendsto (fun j => fit (S j) (H j) (d j)) atTop (𝓝 (best K F)) := by
  refine tendsto_order.2 ⟨?_,fun _ => h.upper⟩
  intro a ha
  by_contra h₀
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨p,hp,he⟩ := extraction_of_frequently_atTop (not_eventually.mp h₀)
  choose k Z hk hz using fun j => below ((not_lt.mp (he j)).trans_lt hab)
  obtain ⟨q,β,x,_,_,_,ht⟩ := (h.restrict hp).compact (k:=k) (Z:=Z) hk
    (Eventually.of_forall fun j => (hz j).le)
  have hu : cost K F β x ≤ b := le_of_tendsto ht (Eventually.of_forall fun j => (hz (q j)).le)
  exact not_lt_of_ge ((h.best_le β x).trans hu) hb
end Planar.QC
