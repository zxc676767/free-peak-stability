import BDZPositive
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ BCW BAV BBF
variable {m : ℕ} {s ε η : ℝ}

def Input (s b : ℝ) (f : Space (m+2) → ℝ) : Prop :=
  Law s f ∧ V.errorV s f=b ∧
    ∃ (ι : Type) (_ : Fintype ι) (X Y : Set (Space (m+2))) (p : Space (m+2))
      (l : ι → Dual (m+2)) (h u : ι → ℝ) (F : ℝ → Space (m+2) → ℝ) (d : ℝ),
      PR.Solid X ∧ p∈X ∧ PR.Solid Y ∧ Facets (NJ.center X p) l h u ∧
      0<OQ.Q X X Y ∧ Realizes s X Y p F ∧ 0<d ∧ f=F d

theorem actual (hs : 0<1+((m+2:ℕ):ℝ)*s) (hε : 0<ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ f : Space (m+2) → ℝ, Input s b f ∧
      dist (FP.dist s f/Real.sqrt b) (BDP.C m s) < ε := by
  obtain ⟨z,hz,hl⟩ := BDP.approach (le_max_left 0 (BDP.C m s-ε))
    (max_lt (positive hs) (sub_lt_self _ hε))
  have hh := BDP.rate_le hs hz
  obtain ⟨ι,inst,X,Y,p,l,h,u,hX,hp,hY,hf,he,rfl⟩ := hz
  obtain ⟨F,D,hF,hd,hb,ht⟩ := BDW.budget hs hX hp hY hf he
  filter_upwards [hd.eventually eventually_mem_nhdsWithin,hb,ht.eventually_const_lt
    ((le_max_right _ _).trans_lt hl),ht.eventually_lt_const (hh.trans_lt
      (lt_add_of_pos_right _ hε))] with b hD hB h₁ h₂
  refine ⟨F (D b),⟨(hF _ hD).1,hB,ι,inst,X,Y,p,l,h,u,F,D b,hX,hp,hY,hf,he,hF,hD,rfl⟩,?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂]

end Planar.BDZ
