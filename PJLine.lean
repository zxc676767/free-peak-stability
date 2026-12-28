import PJCone

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

def arc (a b : Space 2) (t : ℝ) := (1-t) • a + t • b

theorem arc_cont (a b : Space 2) : Continuous (arc a b) := by unfold arc; fun_prop

theorem arc_image (a b : Space 2) : arc a b '' Icc (0:ℝ) 1 = segment ℝ a b := by
  rw [segment_eq_image]
  rfl

private theorem line_volume (a b : Space 1) :
    ∃ C : ℝ, ∀ T : Set ℝ, IsCompact T →
      volume.real ((fun t : ℝ => (1-t) • a + t • b) '' T) = C * volume.real T := by
  obtain ⟨e,he⟩ := coordinates (E:=ℝ) (F:=Space 1) (by simp [Space]) (by simp [Space])
  let k := e.symm (b-a)
  refine ⟨|k|,?_⟩
  intro T hT
  have heq : (fun t : ℝ => (1-t) • a + t • b) '' T =
      (fun y => a + y) '' (e '' (k • T)) := by
    change _ = (fun y => a + y) '' (e '' ((fun t : ℝ => k • t) '' T))
    rw [image_image,image_image]
    apply congrArg (fun f : ℝ → Space 1 => f '' T)
    funext t
    rw [smul_eq_mul,mul_comm k,← smul_eq_mul,map_smul,show e k = b-a from e.apply_symm_apply _,
      smul_sub,sub_smul,one_smul]
    abel
  have hv : volume (e '' (k • T)) = volume (k • T) := by
    rw [← he.measure_preimage ((hT.smul k).image e.continuous).measurableSet.nullMeasurableSet,
      Set.preimage_image_eq _ e.injective]
  rw [heq,PR.vol_translate,Measure.real,hv,Measure.addHaar_smul volume k T,
    Module.finrank_self,pow_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

private theorem line_slice (E : NI.Chart 1) (ha : (E a).1 = 1) (hb : (E b).1 = 1)
    (T : Set ℝ) :
    ND.slice (E '' (arc a b '' T)) 1 =
      (fun t : ℝ => (1-t) • (E a).2 + t • (E b).2) '' T := by
  ext w
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hw⟩
    refine ⟨t,ht,?_⟩
    simpa only [arc,map_add,map_smul,Prod.smul_snd,Prod.snd_add] using congrArg Prod.snd hw
  rintro ⟨t,ht,rfl⟩
  refine ⟨arc a b t,mem_image_of_mem _ ht,?_⟩
  apply Prod.ext
  · simp only [arc,map_add,map_smul,Prod.fst_add,Prod.smul_fst,ha,hb,smul_eq_mul,mul_one]
    ring
  simp only [arc,map_add,map_smul,Prod.snd_add,Prod.smul_snd]

/-- Arbitrary compact portions of a supported segment cut cones of area
proportional to the Lebesgue measure of the corresponding parameter set. -/
theorem cone_arc (ha : p a = 1) (hb : p b = 1) (T : Set ℝ) (ht : IsCompact T) :
    volume.real (NI.cone (arc a b '' T)) =
      volume.real (NI.cone (segment ℝ a b)) * volume.real T := by
  have hn : p ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨E,hE,d,hd,hvol⟩ := NI.chart_exists (n:=1) hn
  obtain ⟨C,hC⟩ := line_volume (E a).2 (E b).2
  have h (S : Set ℝ) (hs : IsCompact S) :
      d * volume.real (NI.cone (arc a b '' S)) =
        1 * ((∫ u in Ioc (0:ℝ) 1, u^1) * (C*volume.real S)) := by
    have h₁ := hs.image (arc_cont a b)
    have h₂ : ∀ x ∈ arc a b '' S, (E x).1 = 1 := by
      rintro _ ⟨t,_,rfl⟩
      rw [hE,arc,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha,hb]
      ring
    rw [← hvol _ (NI.compact_cone h₁),NI.cone_volume h₁ zero_lt_one h₂,
      line_slice E ((hE a).trans ha) ((hE b).trans hb),hC _ hs]
  apply mul_left_cancel₀ hd.ne'
  rw [← arc_image,← mul_assoc,h T ht,h _ isCompact_Icc]
  simp only [Measure.real,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one]
  ring

end Planar.PJ
