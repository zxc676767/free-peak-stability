import FLTrade
import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s m a b ε p B : ℝ}

def modulus (s ε : ℝ) (P : ℝ → Prop) := sSup {v : ℝ |
  ∃ f : Space 1 → ℝ, Law s f ∧ P (M f) ∧ V.errorV s f ≤ ε ∧ FP.dist s f = v}

theorem modulus_true (s ε : ℝ) : modulus s ε (fun _ => True) = FP.modulus 1 s ε := by
  simp [modulus,FP.modulus]

theorem coeff_one (hs : 0 < 1+s) : V.coeff 1 s = 1 := by
  rw [V.coeff,ref0 hs]
  simp [Center.mu,sigma2]
  field_simp
  ring

theorem witness (hs : 0 < 1+s) (hm : 0 < m) (ha : a < (1+s)/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space 1 → ℝ, Law s f ∧ M f = m ∧
      V.errorV s f = ε ∧ a < FP.dist s f / ε := by
  apply FL.realizing one_pos (one hs) hm
  rw [ref0 hs,coeff_one hs]
  simpa [one_add_one_eq_two] using ha

theorem limit_of_upper (hs : 0 < 1+s)
    (hu : ∀ B : ℝ, (1+s)/2 < B → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ f : Space 1 → ℝ, Law s f → V.errorV s f ≤ ε → FP.dist s f ≤ B*ε)
    {P : ℝ → Prop} (hP : ∃ m, 0 < m ∧ P m) :
    Tendsto (fun ε => modulus s ε P / ε) (𝓝[>] 0) (𝓝 ((1+s)/2)) := by
  obtain ⟨m,hm,hpm⟩ := hP
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,witness hs hm ha,
      hu _ (lt_add_one ((1+s)/2))] with ε he hw h
    obtain ⟨f,hf,hf',hd,hv⟩ := hw
    apply hv.trans_le
    apply div_le_div_of_nonneg_right _ (show 0 < ε from he).le
    refine le_csSup ⟨((1+s)/2+1)*ε,?_⟩ ⟨f,hf,hf'.symm ▸ hpm,hd.le,rfl⟩
    rintro _ ⟨g,hg,_,hε,rfl⟩
    exact h g hg hε
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [self_mem_nhdsWithin,witness hs hm (half_pos hs),hu c hc] with ε he hw h
  obtain ⟨f,hf,hf',hd,_⟩ := hw
  apply lt_of_le_of_lt _ hc'
  rw [div_le_iff₀ (show 0 < ε from he)]
  refine csSup_le ⟨_,f,hf,hf'.symm ▸ hpm,hd.le,rfl⟩ ?_
  rintro _ ⟨g,hg,_,hε,rfl⟩
  exact h g hg hε

end Planar.FS

