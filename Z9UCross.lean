import Z9UGamma
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z9U
open ND Dimension Z9R ProbabilityTheory
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c d t u v z : ℝ} {R : ℝ → ℝ}

theorem orig_val (hf : Law 0 f) (hx : 0 < x) :
    cdf (original f) x = Z8F.left f x + Z8F.rho f x := by
  letI := orig_prob hf
  rw [cdf_eq_real,orig_cdf hf hx]

theorem orig_lift (hf : Law 0 f) (ha : 0 < a) :
    cdf (original f) a = (∫ t in Ioc 0 a, Z8F.rho f t) + Z8F.rho f a := by
  rw [orig_val hf ha,Z8F.left_eq hf,MT.headInt]
  congr 1
  have h₁ : (∫ x in Iic 0, Z8F.rho f x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from not_lt.mpr (show x ≤ 0 from hx)) _
  have h₂ := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=a)
    (Z8F.rho_int hf).integrableOn (Z8F.rho_int hf).integrableOn
  rwa [h₁,sub_zero,intervalIntegral.integral_of_le ha.le] at h₂

theorem lift_impossible (hn : 0 < n) (hf : Law 0 f)
    (ha : 0 < a) (hd : 0 < d) (he : cdf (JA.law n) (a+d) < cdf (original f) a)
    (h : ∀ t : ℝ, 0 < t → t ≤ a → Z8F.rho f t ≤ r n (t+d)) : False := by
  have hi : IntegrableOn (fun t => r n (t+d)) (Ioc 0 a) :=
    ((r_cont n).comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hm := setIntegral_mono_on (Z8F.rho_int hf).integrableOn hi measurableSet_Ioc
    (fun t ht => h t ht.1 ht.2)
  rw [orig_lift hf ha] at he
  exact he.not_le ((add_le_add hm (h a ha le_rfl)).trans (gamma_lift hn ha hd))

theorem orig_shift (h : Z9R.Profile f R) (hn : 0 < n) (hf : Law 0 f)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc a b, weight f R t) = cdf (original f) b - cdf (original f) a := by
  rw [h.integral_Ioc hn hf ha hab,orig_val hf ha,orig_val hf (ha.trans_le hab)]

theorem mismatch (h : Z9R.Profile f R) (hn : 0 < n) (hf : Law 0 f)
    (ha : 0 < a) (hd : 0 < a+d) (hab : a < b)
    (he : cdf (JA.law n) (a+d) < cdf (original f) a)
    (he' : cdf (original f) b < cdf (JA.law n) (b+d)) :
    ∃ y ∈ Ioc a b, weight f R y < g n (y+d) := by
  by_contra! hs
  have hi : IntegrableOn (fun t => g n (t+d)) (Ioc a b) :=
    ((g_cont n).comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (h.w_int ha hab.le)
  have hm := setIntegral_mono_on hi hj measurableSet_Ioc hs
  rw [orig_shift h hn hf ha hab.le,gamma_shift hn hd hab.le] at hm
  linarith only [hm,he,he']

theorem mismatch_tail (h : Z9R.Profile f R) (hn : 0 < n) (hf : Law 0 f)
    (hb : 0 < b) (hd : 0 < b+d)
    (he : cdf (original f) b < cdf (JA.law n) (b+d)) :
    ∃ z : ℝ, b < z ∧ g n (z+d) < weight f R z := by
  by_contra! hs
  obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop b).and
    ((tendsto_cdf_atTop (original f)).eventually
      (lt_mem_nhds (by linarith only [he] :
        1+cdf (original f) b-cdf (JA.law n) (b+d) < 1)))).exists
  have hi : IntegrableOn (fun t => g n (t+d)) (Ioc b c) :=
    ((g_cont n).comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp (h.w_int hb hc.le)
  have hm := setIntegral_mono_on hj hi measurableSet_Ioc (fun x hx => hs x hx.1)
  rw [orig_shift h hn hf hb hc.le,gamma_shift hn hd hc.le] at hm
  change 1+cdf (original f) b-cdf (JA.law n) (b+d) < cdf (original f) c at hc'
  linarith only [hm,hc',cdf_le_one (JA.law n) (c+d)]

end Planar.Z9U
