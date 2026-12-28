import BPBase
import BLEquality
import BLExtremal
import HDParameters

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

theorem log_region (hn : 0 < n) (hk : 0 < k) (hm : m ∈ Ioo (0:ℝ) n) :
    ∃ a c, (0 < a ∧ (n:ℝ)-m = HD.deficit n a) ∧
      (0 < c ∧ (n:ℝ)-m = c-HD.r n c) ∧
      Region n 0 k m = Icc (m-(a-m)*((n:ℝ)-m)) ((n:ℝ)-m*HD.r n c) ∧
      ∀ f : Space n → ℝ, Law 0 f → mean f = m →
        (variance f = m-(a-m)*((n:ℝ)-m) ↔
          PR.Model (level f) (Ici 0) (fun y => min y a)) ∧
        (variance f = (n:ℝ)-m*HD.r n c ↔
          PR.Model (level f) (Ici 0) (fun y => y+c)) := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  obtain ⟨a,c',⟨ha,_,he⟩,hr,ho⟩ := boundaries hn hs hk (m:=m) (by rwa [mu_log])
  have h₁ := (HD.low_equation hn ha).mpr he
  have h₂ := (HD.high_equation n hr.1).mpr hr.2
  obtain ⟨_,_,hv,hw⟩ := HD.log_endpoints hn ha hr.1 h₁ h₂
  refine ⟨a,c',⟨ha,h₁⟩,⟨hr.1,h₂⟩,by rw [← hv,← hw];exact ho.1,?_⟩
  intro f hf he'
  rw [← hv,← hw,(ho.2 f hf he').1,(ho.2 f hf he').2,low_geometric_iff hf ha (by simp),
    PR.upper_geometric_iff hf hn hr.1.le]
  have el : BP.low 0 a = fun y => min y a := by ext; simp [BP.low,T]
  have eh : high 0 c' = fun y => y+c' := by ext; simp [BP.high,T]
  rw [el,eh]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Planar.BL
