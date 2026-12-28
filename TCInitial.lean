import TFBase

/-! Initial intervals of an antitone likelihood, including empty and full level sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

def sliceSet (I : Set ℝ) (g : ℝ → ℝ) (u : ℝ) := {t | t ∈ I ∧ u < g t}

theorem slice_open (hd : Dom I) (hg : ContinuousOn g I) (u : ℝ) :
    IsOpen (sliceSet I g u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hs := hd.isOpen.mem_nhds hx.1
  exact (show ∀ᶠ t in 𝓝 x, t ∈ I from hs).and ((hg.continuousAt hs).eventually (Ioi_mem_nhds hx.2))

theorem slice_pair_open (hd : Dom I) (hg : ContinuousOn g I) :
    IsOpen {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 < g p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hs := hd.isOpen.mem_nhds hp.1
  have hc : ContinuousAt (fun z : ℝ × ℝ => g z.1) p :=
    (hg.continuousAt hs).comp continuous_fst.continuousAt
  exact (continuous_fst.continuousAt.eventually hs).and
    (continuous_snd.continuousAt.eventually_lt hc hp.2)

theorem initial_integral (hd : Dom I) (hm : AntitoneOn g I)
    (h₀ : (∫ t in I, f t) = 0)
    (hc : ∀ z ∈ I, (∫ t in Iic z, f t ∂volume.restrict I) ≤ 0) (u : ℝ) :
    (∫ t in sliceSet I g u, f t ∂volume.restrict I) ≤ 0 := by
  let A := sliceSet I g u
  have hi : A ⊆ I := fun _ ht => ht.1
  change (∫ t in A, f t ∂volume.restrict I) ≤ 0
  rcases A.eq_empty_or_nonempty with he|hne
  · simp [he]
  by_cases hall : I ⊆ A
  · rw [Subset.antisymm hi hall,Measure.restrict_restrict_of_subset (Subset.refl I),h₀]
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hall
  have hub : y ∈ upperBounds A := by
    intro x hx
    exact le_of_not_ge fun h => hy' ⟨hy,hx.2.trans_le (hm hy hx.1 h)⟩
  let z := sSup A
  have hb : BddAbove A := ⟨y,hub⟩
  obtain ⟨x,hx⟩ := (show A.Nonempty from hne)
  have hz : z ∈ I := hd.lower hy ((hd.pos _ (hi hx)).trans_le (le_csSup hb hx))
    (csSup_le hne hub)
  have hne' : ∀ᵐ t : ℝ, t ≠ z := by simp [ae_iff]
  have he : A =ᵐ[volume.restrict I] Iic z := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,ae_restrict_of_ae hne'] with t ht ht'
    apply propext
    refine ⟨fun h => le_csSup hb h,fun h => ?_⟩
    obtain ⟨v,hv,htv⟩ := exists_lt_of_lt_csSup hne (lt_of_le_of_ne (show t ≤ z from h) ht')
    exact ⟨ht,hv.2.trans_le (hm ht hv.1 htv.le)⟩
  rw [Measure.restrict_congr_set he]
  exact hc z hz

end Planar.TF

