import VFCross

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem signed_cut {G : ℝ → ℝ} (hi : IntegrableOn G (Ioi 0)) (he : (∫ x in Ioi (0:ℝ), G x)=0)
    (ha : 0 ≤ a) :
    (∫ x in Ioc (0:ℝ) a, G x) ≤ (∫ x in Ioi (0:ℝ), |G x|)/2 := by
  have h := split hi ha
  have h' := split (G:=fun x => |G x|) hi.abs ha
  have h₁ : (∫ x in Ioc (0:ℝ) a, G x) ≤ ∫ x in Ioc (0:ℝ) a, |G x| :=
    integral_mono (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set Ioc_subset_Ioi_self).integrable.abs (fun _ => le_abs_self _)
  have h₂ : (∫ x in Ioi a, -G x) ≤ ∫ x in Ioi a, |G x| :=
    integral_mono ((hi.mono_set (Ioi_subset_Ioi ha)).integrable.neg)
      (hi.mono_set (Ioi_subset_Ioi ha)).integrable.abs (fun _ => neg_le_abs _)
  rw [integral_neg] at h₂
  linarith only [h,h',h₁,h₂,he]

theorem signed_exact {G : ℝ → ℝ} (hi : IntegrableOn G (Ioi 0)) (he : (∫ x in Ioi (0:ℝ), G x)=0)
    (ha : 0 ≤ a) (h₁ : ∀ x ∈ Ioc 0 a, 0 ≤ G x) (h₂ : ∀ x ∈ Ioi a, G x ≤ 0) :
    (∫ x in Ioc (0:ℝ) a, G x) = (∫ x in Ioi (0:ℝ), |G x|)/2 := by
  have h := split hi ha
  have h' := split (G:=fun x => |G x|) hi.abs ha
  have hi₁ : (∫ x in Ioc (0:ℝ) a, |G x|) = ∫ x in Ioc (0:ℝ) a, G x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonneg (h₁ _ hx)
  have hi₂ : (∫ x in Ioi a, |G x|) = ∫ x in Ioi a, -G x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => abs_of_nonpos (h₂ _ hx)
  rw [hi₁,hi₂,integral_neg] at h'
  linarith only [h,h',he]

def probe (n : ℕ) (s c a : ℝ) := ∫ x in Ioc (0:ℝ) a, flat n s c x - ref n s x

theorem tv_cross (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    (∀ a ≥ 0, probe n s c a ≤ V.dist n s c) ∧ ∃ a > 0, probe n s c a = V.dist n s c := by
  have hi := (density_stats hs hc).1
  have hj := (ref_stats hs).1
  let G := fun y => flat n s c y - ref n s y
  have hh : IntegrableOn G (Ioi 0) := hi.sub hj
  have he : (∫ y in Ioi (0:ℝ), G y) = 0 := by
    unfold G
    rw [integral_sub hi.integrable hj.integrable,(density_stats hs hc).2.2.2.1,(ref_stats hs).2.1,sub_self]
  obtain ⟨a,ha,h₁,h₂⟩ := crossing hs hc
  exact ⟨fun _ ha' => signed_cut hh he ha',a,ha,signed_exact hh he ha.le
    (fun t ht => sub_nonneg.mpr (h₁ t ht)) (fun t ht => sub_nonpos.mpr (h₂ t ht))⟩

end Planar.V.Flat
