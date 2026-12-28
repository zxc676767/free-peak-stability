import FLSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

theorem monotone_pressure (hf : Law s f) (ha : 0 ≤ a) (hb : a ≤ b) :
    pressure f b ≤ pressure f a :=
  integral_mono (pressure_int hf (ha.trans hb)) (pressure_int hf ha)
    (fun x => max_le_max (sub_le_sub_left hb (f x)) le_rfl)

theorem small_pos (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) : 0 < Flat.small n s 0 d := by
  rw [Flat.small]
  simp only [pow_zero,mul_one]
  rw [integral_Ioc_eq_integral_Ioo]
  exact Cmp.pos_mass Ioo_subset_Ioi_self isOpen_Ioo (nonempty_Ioo.mpr hd)
    (Flat.ref_stats hs).1 (fun _ => ref_pos hs)

theorem cdf_lip (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ht : 0 < t) (hd : 0 < d) :
    Flat.small n s 0 (d+t) ≤ Flat.small n s 0 t + peak n s*d := by
  have hi := (Flat.ref_stats hs).1
  have h₁ := hi.mono_set (Ioc_subset_Ioi_self (b:=t))
  have h₂ := hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht.le) :
    Ioc t (d+t) ⊆ Ioi 0)
  rw [Flat.small,Flat.small]
  simp only [pow_zero,mul_one]
  rw [← Ioc_union_Ioc_eq_Ioc ht.le (le_add_of_nonneg_left hd.le),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂]
  apply add_le_add_left
  have hc : IntegrableOn (fun _ => peak n s) (Ioc t (d+t)) :=
    integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioc]))
  have hu := setIntegral_mono_on h₂ hc measurableSet_Ioc
    (fun x hx => peak_bound hn hs (ht.trans hx.1))
  rwa [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_right,
    max_eq_left hd.le,smul_eq_mul,mul_comm] at hu

end Planar.FL

