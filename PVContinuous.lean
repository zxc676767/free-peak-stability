import PVTail
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PV
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {E : ℝ → Set Ω} {F B L : ℝ → ℝ} {s c : ℝ}

theorem endpoints (h : FG.QuantileData μ Z E F) (hp : ∀ᵐ ω ∂μ, 0<Z ω) :
    F (-1)=0 ∧ F 1=0 := by
  have hl : (-1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  have hr : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  constructor
  · have he : Tendsto (fun _ : ℕ => F (-1)) atTop (𝓝 0) :=
      (lower_limit h hp).comp (tendsto_const_nhdsWithin hl)
    exact tendsto_nhds_unique tendsto_const_nhds he
  rw [h.formula 1 hr,h.upper]
  norm_num

theorem quantile_cont (h : FG.QuantileData μ Z E F) (hp : ∀ᵐ ω ∂μ, 0<Z ω) :
    ContinuousOn F (Icc (-1:ℝ) 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with he|hl
  · subst c
    unfold ContinuousWithinAt
    rw [(endpoints h hp).1]
    exact lower_limit h hp
  rcases hc.2.eq_or_lt with he|hr
  · subst c
    unfold ContinuousWithinAt
    rw [(endpoints h hp).2]
    have ht : Tendsto (fun c : ℝ => c) (𝓝[Icc (-1:ℝ) 1] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hu := ht.const_sub 1
    rw [sub_self] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (h.bounds t ht').1
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (h.bounds t ht').2
  have hi := h.strict.concaveOn.continuousOn_interior
  rw [interior_Icc] at hi
  exact (hi.continuousAt (isOpen_Ioo.mem_nhds ⟨hl,hr⟩)).continuousWithinAt

theorem regular (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) :
    ContinuousOn B (Icc (-1:ℝ) 1) ∧ ContinuousOn L (Icc (-1:ℝ) 1) ∧
    B (-1)=0 ∧ B 1=0 ∧ L (-1)=0 ∧ L 1=0 := by
  have hs' : 0<1+2*s := by push_cast at hs; exact hs
  letI := LB.ν_prob hs'
  letI := LB.unit_prob
  obtain ⟨⟨_,hb⟩,⟨_,hl⟩⟩ := hq
  have hz := LB.Z_pos hs'
  have hw : ∀ᵐ z ∂LB.unit.prod (LB.ν s), 0<LB.W s z := by
    filter_upwards [LB.W_nn hs',LB.W_atomless hs' 0] with z hn he
    exact lt_of_le_of_ne hn (Ne.symm he)
  exact ⟨quantile_cont hb hz,quantile_cont hl hw,(endpoints hb hz).1,
    (endpoints hb hz).2,endpoints hl hw⟩

theorem objective_cont (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) :
    ContinuousOn (FG.objective B L) (Icc (-1:ℝ) 1) := by
  obtain ⟨hb,hl,_⟩ := regular hs hq
  have hn : MapsTo (fun t => -t) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := fun _ => FG.neg_mem
  have hu := Real.continuous_sqrt.comp_continuousOn
    ((hb.comp continuous_neg.continuousOn hn).mul (hl.comp continuous_neg.continuousOn hn))
  intro x hx
  exact (hb x hx).tendsto.min (hu x hx).tendsto

theorem objective_end (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hc : c= -1 ∨ c=1) : FG.objective B L c=0 := by
  obtain ⟨_,_,hl,hr,_⟩ := regular hs hq
  rcases hc with rfl|rfl <;> simp [FG.objective,hl,hr]

end Planar.PV
