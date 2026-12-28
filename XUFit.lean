import XUClass

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref
variable {n : ℕ} {A B K : Set (Space n)} {x z : Space n}
  {a b c d r t u v s y : ℝ} {f g : Space n → ℝ}

variable {P Q : Set (Space n)} {p q : Space n}

/-- Contract towards the smaller of the two comparison radii. The choice
of direction removes any multiplicative loss in the triangle inequality. -/
theorem contract (ha : PR.Solid A) (hb : PR.Solid B) (hk : PR.Solid K)
    (hd : 0<d) (hu : 0<u) (hv : u≤v) (p q : Space n) :
    QC.fit A B d*d ≤ delta A (shell K p u)+delta B (shell K q v) := by
  have h := hu.trans_le hv
  have hq := div_pos hu h
  let x := p-(u/v) • q
  have he : shell (shell K q v) x (u/v) = shell K p u := by
    rw [shell,shell,shell,image_image]
    simp only [smul_add,smul_smul,div_mul_cancel₀ _ h.ne',←add_assoc,x,sub_add_cancel]
  refine ((le_div_iff₀ hd).mp (QC.fit_le A B x hd hq)).trans ?_
  refine (delta_triangle ha.compact (shell_compact hk p u)
    (shell_compact hb x (u/v))).trans (add_le_add le_rfl ?_)
  rw [delta_symm,←he,delta_shell _ _ _ hq]
  exact mul_le_of_le_one_left (delta_nn ..) (pow_le_one₀ hq.le ((div_le_one h).mpr hv))

theorem small (ha : PR.Solid A) (hp : IsCompact P) (hv : volume.real P=0) :
    volume.real A ≤ delta A P := by
  have h := QD.volume_delta ha.compact hp
  rwa [hv,sub_zero,abs_of_nonneg measureReal_nonneg] at h

theorem price (ha : PR.Solid A) (hb : PR.Solid B) (hk : PR.Solid K) (hd : 0<d)
    (hp : IsCompact P ∧ (volume.real P=0 ∨ ∃ u>0, P=shell K p u))
    (hq : IsCompact Q ∧ (volume.real Q=0 ∨ ∃ u>0, Q=shell K q u))
    (h₁ : r≤volume.real A) (h₂ : r≤volume.real B)
    (h₃ : r≤QC.fit A B d*d) (h₄ : r≤QC.fit B A d*d) :
    r≤delta A P + delta B Q := by
  rcases hp with ⟨hc,h₀|⟨u,hu,rfl⟩⟩
  · exact (h₁.trans (small ha hc h₀)).trans (le_add_of_nonneg_right (delta_nn ..))
  rcases hq with ⟨hc',h₀|⟨v,hv,rfl⟩⟩
  · exact (h₂.trans (small hb hc' h₀)).trans (le_add_of_nonneg_left (delta_nn ..))
  rcases le_total u v with h|h
  · exact h₃.trans (contract ha hb hk hd hu h p q)
  rw [add_comm]
  exact h₄.trans (contract hb ha hk hd hv h q p)

theorem free_price (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (ha : PR.Solid A) (hb : PR.Solid B) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (h₁ : r≤volume.real A) (h₂ : r≤volume.real B)
    (h₃ : r≤QC.fit A B d*d) (h₄ : r≤QC.fit B A d*d)
    (a b : ℝ) (hg : Law s g) (hm : mean g = Center.mu n s) :
    r≤delta A (u • HI.slice g (M f) a) + delta B (v • HI.slice g (M f) b) := by
  obtain ⟨z,K,hK,h₀,_,he⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,hm⟩
  exact price ha hb hK hd (classify hn hf.M_eq.1 hg hK h₀ he hu a)
    (classify hn hf.M_eq.1 hg hK h₀ he hv b) h₁ h₂ h₃ h₄

end Planar.XU
