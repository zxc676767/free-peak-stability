import JGTVNear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

variable {U V A B : Set (Space n)}

def SameRay (W A : Set (Space n)) := A=∅ ∨ ∃ t>0, A=shell W 0 t

theorem aligned (hf : Law s f) (hg : Law s g) (hW : PR.Solid W) (h₀ : 0 ∈ W)
    (he : g=TD.gauge s (M g) W z) (hy : M f*Real.exp (-y) ≠ M g) (hr : 0<r) :
    ∃ A, SameRay W A ∧ HI.slice g (M f) y = shell A z r := by
  rcases lt_or_gt_of_ne hy with h|h
  · let p := M f*Real.exp (-y)
    let t := Real.log (M g/p)
    have hp : 0<p := mul_pos hf.M_eq.1 (Real.exp_pos _)
    have hm := hg.M_eq.1
    have ht : 0<t := Real.log_pos ((one_lt_div hp).mpr h)
    have heq : p=M g*Real.exp (-t) := by
      rw [Real.exp_neg,show Real.exp t=M g/p from Real.exp_log (div_pos hm hp),
        inv_div,mul_div_cancel₀ _ hm.ne']
    refine ⟨shell W 0 (T s t/r),Or.inr ⟨_,div_pos (T_pos s ht) hr,rfl⟩,?_⟩
    have hh : HI.slice g (M f) y = shell W z (T s t) := by
      ext x
      change p≤g x ↔ _
      rw [heq]
      exact (show M g*Real.exp (-t)≤g x ↔ M g*Real.exp (-t)≤TD.gauge s (M g) W z x
        from by rw [← he]).trans (TD.level_gauge hm hW h₀ ht)
    rw [hh]
    simp [shell,image_image,smul_smul,mul_div_cancel₀ _ hr.ne']
  refine ⟨∅,Or.inl rfl,?_⟩
  simp only [shell,image_empty]
  exact Set.eq_empty_of_forall_not_mem fun x hx => (not_le.mpr h)
    (le_trans (show M f*Real.exp (-y)≤g x from hx) (hg.M_eq.2 _))

theorem ray_compact (hW : PR.Solid W) (h : SameRay W A) : IsCompact A := by
  rcases h with rfl|⟨t,_,rfl⟩
  · exact isCompact_empty
  exact shell_compact hW _ _

theorem ray_nested (hW : PR.Solid W) (h₀ : 0∈W)
    (ha : SameRay W A) (hb : SameRay W B) : A⊆B ∨ B⊆A := by
  rcases ha with rfl|⟨t,ht,rfl⟩
  · exact Or.inl (empty_subset _)
  rcases hb with rfl|⟨u,hu,rfl⟩
  · exact Or.inr (empty_subset _)
  exact (le_total t u).imp (fun h => shell_mono hW h₀ ht h) (fun h => shell_mono hW h₀ hu h)

theorem nested_estimate (hu : IsCompact U) (hv : IsCompact V)
    (ha : IsCompact A) (hb : IsCompact B)
    (h : A⊆B ∨ B⊆A) {p q : ℝ} (h₁ : delta U A ≤ p) (h₂ : delta V B ≤ p)
    (h₃ : |1-volume.real U|≤q) (h₄ : |1-volume.real V|≤q) :
    delta U V ≤ 4*p+2*q := by
  have aux {A B : Set (Space n)} (ha : IsCompact A) (hb : IsCompact B) (h : A⊆B) :
      delta A B = volume.real B-volume.real A := by
    rw [delta,diff_eq_empty.mpr h,measureReal_empty,zero_add,
      measureReal_diff h ha.measurableSet hb.measure_lt_top.ne]
  have hl := vol_gap hu ha
  have hr := vol_gap hv hb
  rw [← delta_symm] at h₁ h₂
  have hl' := (vol_gap ha hu).trans (add_le_add_left h₁ _)
  have hr' := (vol_gap hb hv).trans (add_le_add_left h₂ _)
  rw [delta_symm] at h₁ h₂
  have hmid : delta A B ≤ 2*p+2*q := by
    rcases h with h|h
    · rw [aux ha hb h]
      linarith only [hr,h₂,hl',(abs_le.mp h₃).2,(abs_le.mp h₄).1]
    rw [delta_symm,aux hb ha h]
    linarith only [hl,h₁,hr',(abs_le.mp h₃).1,(abs_le.mp h₄).2]
  have hlast := delta_triangle hu ha hv
  have htail := delta_triangle ha hb hv
  rw [delta_symm B V] at htail
  linarith only [h₁,h₂,hmid,hlast,htail]

end Planar.JGTV
