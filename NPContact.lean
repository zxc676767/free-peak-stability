import NJResult
import LDEnvelope
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


def Covers (G : Set (Space n)) (X Y : Space n → Space n) :=
  ∀ S : Set (Space n), (1:ℝ≥0∞) ≤ volume (X '' S) + volume (Y '' (G \ S))

theorem Covers.lower (h : Covers G X Y) (hg : MeasurableSet G)
    (hx : LipschitzWith 2 X) (hy : LipschitzWith 2 Y)
    (hs : ∀ x, X x + Y x = 2 • x)
    (hSym : ∀ x, DifferentiableAt ℝ X x →
      ∀ u v, ⟪fderiv ℝ X x u, v⟫ = ⟪u, fderiv ℝ X x v⟫) :
    1 ≤ volume G := by
  refine (LR.one_le_min hg hx hy (fun S _ _ => h S)).trans ?_
  have he := LR.ae_estimate hx hy hs hSym
  refine le_trans (b:=∫⁻ _ in G, (1:ℝ≥0∞)) (lintegral_mono_ae ?_) (by simp)
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hx,sq_nonneg (LR.gap X x)]

/-- Retain a set of near full volume on which both marginals belong
to the prescribed bodies. The second one need not do so on all of C. -/
structure Tight (B C G : Set (Space n)) (Y : Space n → Space n) : Prop where
  sub : G ⊆ C
  meas : MeasurableSet G
  mem : ∀ x∈G, Y x ∈ B
  mass : 1 ≤ volume G

theorem exists_tight (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hA : volume.real A=1) (hB : volume.real B=1) (hm : C=JS.mix A B (1/2)) :
    ∃ X Y G, Transport A C X Y ∧ Tight B C G Y := by
  obtain ⟨f,g,h⟩ := LN.potential_exists ha.compact hb.compact ha.convex hA hB
  obtain ⟨X,Y,hp⟩ := LO.graph_exists ha.compact ha.nonempty h.convex h.first
  have hh (x) : X x+Y x = (2:ℕ) • x := by rw [hp.eq,two_smul,two_smul]
  have hc : PR.Solid C := hm.symm ▸ LT.mix_solid ha hb
    (JS.mix_lb hn ha hb hA hB (r:=1/2) (by norm_num))
  let G := C ∩ Y ⁻¹' B
  have hg : MeasurableSet G :=
    hc.compact.measurableSet.inter (hp.lip.2.continuous.measurable hb.compact.measurableSet)
  have ht : Covers G X Y := by
    intro S
    apply h.cover
    intro x hx y hy he
    let u := (1/2:ℝ) • (x+y)
    have hu : u ∈ C := by
      rw [hm]
      unfold JS.mix u
      rw [smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
      exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
    have h₁ : X u = x :=
      (hp.supp _).unique (u:=x) (v:=y) ⟨hx,h.support hx hy he⟩
        (by rw [hp.eq];unfold u;rw [smul_smul];norm_num)
    have h₂ : Y u = y := by
      have h₀ := hp.eq u
      rw [h₁,show (2:ℝ) • u = x+y by unfold u;rw [smul_smul];norm_num] at h₀
      exact add_left_cancel h₀
    by_cases hv : u ∈ S
    · exact Or.inl ⟨u,hv,h₁⟩
    exact Or.inr ⟨u,⟨⟨hu,show Y u ∈ B by rwa [h₂]⟩,hv⟩,h₂⟩
  refine ⟨X,Y,G,⟨ha,hc,hA,fun x => (hp.supp x).1,hp.lip.1,hp.lip.2,hh,hp.symmetric,?_⟩,
    inter_subset_left,hg,fun _ hx => hx.2,ht.lower hg hp.lip.1 hp.lip.2 hh hp.symmetric⟩
  exact fun S _ _ => (ht S).trans (add_le_add le_rfl (measure_mono (image_mono
    (diff_subset_diff_left inter_subset_left))))

end Planar.NP
