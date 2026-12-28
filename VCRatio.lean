import VModel
import TSSharp

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


theorem ref_pos (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) : 0 < ref n s x := by
  rw [ref_eq hs hx]
  exact p₀_pos hs hx

theorem ref_int (hs : 0 < 1+(n:ℝ)*s) : IntegrableOn (ref n s) (Ioi 0) := by
  have h := p_int (Center.cube n) (Center.W_measurable n s)
  apply h.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (ref_eq hs hx).symm

theorem pos_mass {A : Set ℝ} (ha : A ⊆ Ioi (0:ℝ)) (ho : IsOpen A) (hn : A.Nonempty)
    (hq : IntegrableOn Q (Ioi 0)) (hp : ∀ y > 0, 0 < Q y) : 0 < ∫ y in A, Q y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hq.mono_set ha)).mpr
  · exact (ho.measure_pos volume hn).trans_le (measure_mono fun _ ht => ⟨(hp _ (ha ht)).ne',ht⟩)
  filter_upwards [ae_restrict_mem ho.measurableSet] with t ht
  exact (hp t (ha ht)).le

theorem local_mass {A : Set ℝ} (ha : A ⊆ Ioi (0:ℝ)) (ho : IsOpen A)
    (hp : IntegrableOn P (Ioi 0)) (hq : IntegrableOn Q (Ioi 0))
    (he : ∀ t ∈ A, u*Q t ≤ |P t - Q t|) :
    u*(∫ t in A,Q t) ≤ 2*V.tv P Q := by
  have hi : IntegrableOn (fun t => |P t - Q t|) (Ioi 0) := (hp.sub hq).abs
  rw [V.tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => ha h))
  apply integral_mono_ae ((hq.mono_set ha).integrable.const_mul _) (hi.mono_set ha)
  filter_upwards [ae_restrict_mem ho.measurableSet] with t ht
  exact he _ ht

def side (Q : ℝ → ℝ) (x : ℝ) := min (∫ t in Ioo 0 x, Q t) (∫ t in Ioi x, Q t)

theorem side_pos (hq : IntegrableOn Q (Ioi 0)) (h : ∀ y > 0, 0 < Q y) (hx : 0 < x) :
    0 < side Q x :=
  lt_min (pos_mass Ioo_subset_Ioi_self isOpen_Ioo (nonempty_Ioo.mpr hx) hq h)
    (pos_mass (Ioi_subset_Ioi hx.le) isOpen_Ioi nonempty_Ioi hq h)

theorem point_ratio (hp : IntegrableOn P (Ioi 0)) (hq : IntegrableOn Q (Ioi 0))
    (h : ∀ y > 0, 0 < Q y)
    (hm : AntitoneOn (fun y => P y/Q y) (Ioi 0)) (hx : 0 < x) :
    |P x/Q x-1| * side Q x ≤ 2 * V.tv P Q := by
  rcases le_total 1 (P x/Q x) with e|e
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    apply local_mass Ioo_subset_Ioi_self isOpen_Ioo hp hq
    intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr e),sub_mul,one_mul]
    exact (sub_le_sub_right ((le_div_iff₀ (h t ht.1)).mp
      (hm ht.1 hx ht.2.le)) _).trans (le_abs_self _)
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
  apply local_mass (Ioi_subset_Ioi hx.le) isOpen_Ioi hp hq
  intro t ht
  rw [abs_of_nonpos (sub_nonpos.mpr e),neg_sub,sub_mul,one_mul,abs_sub_comm]
  exact (sub_le_sub_left ((div_le_iff₀ (h t (lt_trans hx ht))).mp
    (hm hx (lt_trans hx ht) (le_of_lt ht))) _).trans (le_abs_self _)

theorem law_point (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hx : 0 < x) :
    |V.lift f x/ref n s x-1| * side (ref n s) x ≤ 2 * TS.best n s * TS.deficit n s f := by
  letI := hf.sampling_prob
  obtain ⟨F,hF,ht⟩ := info_arc hf hn
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (TS.linear hf hn hs).1 (by norm_num : (0:ℝ) ≤ 2))
  rw [← tv_law hf hn hs]
  apply point_ratio (p_int _ (info_meas hf)).integrableOn (ref_int hs) (fun _ => ref_pos hs) _ hx
  intro u hu v hv huv
  simp only [ref_eq hs (show 0 < u from hu),ref_eq hs (show 0 < v from hv)]
  exact ratio_antitone hs hF ht hu hv huv

end Planar.V.Cmp
