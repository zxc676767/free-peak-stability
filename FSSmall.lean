import FSPress

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension V.Free FL
variable {s c δ E t R d : ℝ} {f g G h : Space 1 → ℝ}

theorem pressure_flat_le (hs : 0 < 1+s) (hg : Law s g) (hp : BL.ProfileOf g (BP.high s c))
    (hc : 0 ≤ c) (hc' : 0 < c → c ∈ BP.interval (-s)) (hd : 0 < δ) :
    pressure g (M g * Real.exp (-δ)) ≤ V.Flat.small 1 s 0 (BP.time (-s) c+δ) := by
  obtain ⟨G,ha,hr,htm⟩ := cap_extension hs hg hp hc hc'
  have hδ := add_pos_of_nonneg_of_pos htm hd
  have h₀ := (mul_pos hg.M_eq.1 (Real.exp_pos (-δ))).le
  have h₁ : M g * Real.exp (-δ) ≤ M g :=
    mul_le_of_le_one_right hg.M_eq.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
  have h₂ : pressure g (M g * Real.exp (-δ)) ≤ 1 :=
    (integral_mono (pressure_int hg h₀) hg.integrable
      (fun x => max_le (sub_le_self _ h₀) (hg.nonneg _))).trans_eq hg.mass
  have he : M G * Real.exp (-(BP.time (-s) c+δ)) = (1-lost 1 s c) * (M g * Real.exp (-δ)) := by
    rw [ha.peak,neg_add,Real.exp_add,Real.exp_neg (BP.time (-s) c)]
    field_simp
    ring
  rw [← pressure_eq ha.law one_pos (one hs) ha.mean hδ,he,clip_pressure hg ha.law hr ha.clip h₀ h₁]
  have hl : 0 ≤ lost 1 s c := V.Flat.small_nonneg (one hs) _
  linarith only [mul_nonneg hl (sub_nonneg.mpr h₂)]

theorem small_constants {b : ℝ} (hs : 0 < 1+s) (hb : 0 < b) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ a : ℝ, 0 < a ∧ ∀ c : ℝ, 0 ≤ c → c < a →
      (0 < c → c ∈ BP.interval (-s)) ∧
      2 * FL.factor 1 s * V.ref 1 s (BP.time (-s) c+δ) ≤ b ∧
      ∀ g : Space 1 → ℝ, Law s g → BL.ProfileOf g (BP.high s c) →
        FL.pressure g (M g * Real.exp (-δ)) ≤ b := by
  have h₀ : V.ref 1 s 0 = 0 := by simp [V.Flat.p_formula,T_zero]
  have h₁ : Tendsto (fun d => 2 * FL.factor 1 s * V.ref 1 s d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [h₀,mul_zero] using (((V.Flat.p_cont 1 s).continuousAt.tendsto
      (x:=0)).const_mul (2 * FL.factor 1 s)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h₁.eventually (eventually_lt_nhds hb)).and
      ((V.Flat.small0 1 s).eventually (eventually_lt_nhds hb)))
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((V.Flat.small_param s).and ((tendsto_nhdsWithin_iff.mp (V.Flat.delta_zero s)).1.eventually
      (eventually_lt_nhds (half_pos hu))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (half_pos hu))] with δ hδ hd
  refine ⟨a,ha,?_⟩
  intro c hc hc'
  have h₂ : 0 < c → c ∈ BP.interval (-s) := fun h => (ha' ⟨h,hc'⟩).1
  have h₃ : BP.time (-s) c ∈ Ico 0 (u/2) := by
    rcases hc.eq_or_lt with h|h
    · subst c
      rw [show BP.time (-s) 0 = 0 by simp [BP.time]]
      exact ⟨le_rfl,half_pos hu⟩
    exact ⟨(MT.time_pos (h₂ h)).le,(ha' ⟨h,hc'⟩).2⟩
  have h₄ := hu' (show BP.time (-s) c+δ ∈ Ioo 0 u from
    ⟨add_pos_of_nonneg_of_pos h₃.1 hδ,by linarith only [h₃.2,show δ < u/2 from hd]⟩)
  exact ⟨h₂,h₄.1.le,fun g hg hp => (pressure_flat_le hs hg hp hc h₂ hδ).trans h₄.2.le⟩

end Planar.FS

