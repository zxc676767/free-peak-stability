import BDXResult
import BDMResult
import BCWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BAV BCQ
variable {F : ℝ → Space (n+1) → ℝ} {D : ℕ → ℝ} {y : ℝ}

theorem majorant (hn : 1<n+1) (hk : PR.Solid K) (hz : 0∈K) (hf : Facets K l h m)
    (hp : PR.Solid P) (hF : Realizes s K P 0 F) (b : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    ∃ V C : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ),
      (PR.Solid (trial l h b d) ∧ 0∈trial l h b d ∧ volume.real (trial l h b d)≤V) ∧
      ∀ y>0, BDD.pos s β (F d) (trial l h b d) (d • x) d y ≤
        C*Real.exp (-y)*(T s y+1)^(n+1) ∧
        BDD.neg s β (F d) (trial l h b d) (d • x) d y ≤ C*Real.exp (-y)*(T s y+1)^(n+1) := by
  obtain ⟨L,V,hw⟩ := BDX.valid hk hf hz b
  obtain ⟨M,hm⟩ := BDM.dominate (W:=trial l h b) (C:=L) hn hk hz hp β x
    (hw.mono fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.2⟩)
  refine ⟨V,M,?_⟩
  filter_upwards [self_mem_nhdsWithin,hw,hm] with d hd ht hb
  refine ⟨⟨ht.1,ht.2.1,ht.2.2.1⟩,?_⟩
  intro y hy
  have h₀ : NJ.center K 0=K := by ext; simp [NJ.center]
  have he := hb (T s y) (T_pos s hy)
  change 0<d at hd
  rw [HG.delta] at he
  rw [BDD.pos,BDD.neg,(hF _ hd).2.1 y hy.le,h₀]
  have aux {q : ℝ} (hq : q≤M*d*(T s y+1)^(n+1)) :
      Real.exp (-y)*q/d ≤ M*Real.exp (-y)*(T s y+1)^(n+1) := by
    rw [div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans_eq (by ring)
  exact ⟨aux ((le_add_of_nonneg_right measureReal_nonneg).trans he),
    aux ((le_add_of_nonneg_left measureReal_nonneg).trans he)⟩

end Planar.BDW
