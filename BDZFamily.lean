import BDZActual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ BCW BAV BBF
variable {m : ℕ} {s ε η : ℝ}


theorem family (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ F : ℝ → Space (m+2) → ℝ, (∀ᶠ b in 𝓝[>] (0:ℝ), Input s b (F b)) ∧
      Tendsto (fun b => FP.dist s (F b)/Real.sqrt b) (𝓝[>] (0:ℝ)) (𝓝 (BDP.C m s)) := by
  let D := fun b (f : Space (m+2) → ℝ) => dist (FP.dist s f/Real.sqrt b) (BDP.C m s)
  let S := fun b => D b '' {f | Input s b f}
  have hl (b) : BddBelow (S b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact dist_nonneg
  have hx : ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ f, Input s b f ∧ D b f < sInf (S b)+b := by
    filter_upwards [actual hs one_pos,eventually_mem_nhdsWithin] with b hb hp
    obtain ⟨f,hf,_⟩ := hb
    obtain ⟨x,⟨g,hg,rfl⟩,hg'⟩ := exists_lt_of_csInf_lt
      (show (S b).Nonempty from ⟨D b f,f,hf,rfl⟩) (lt_add_of_pos_right _ (show 0<b from hp))
    exact ⟨g,hg,hg'⟩
  let F := fun b => if h : ∃ f, Input s b f ∧ D b f < sInf (S b)+b then h.choose else 0
  have hu : ∀ᶠ b in 𝓝[>] (0:ℝ), Input s b (F b) ∧ D b (F b) < sInf (S b)+b := by
    filter_upwards [hx] with b hb
    unfold F
    rw [dif_pos hb]
    exact hb.choose_spec
  refine ⟨F,hu.mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [hu,actual hs (half_pos he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))] with b hb hf h
  obtain ⟨f,hf,hf'⟩ := hf
  have hn := csInf_le (hl b) (show D b f∈S b from ⟨f,hf,rfl⟩)
  exact hb.2.trans ((add_lt_add (hn.trans_lt hf') (show b<ε/2 from h)).trans_eq (add_halves ε))

end Planar.BDZ
