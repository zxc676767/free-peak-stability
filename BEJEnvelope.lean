import BEZResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEJ
open Dimension NI ND NP NJ OP
variable {m : ℕ} {A X Y : Set (Space (m+2))} {z : Space (m+2)}
  {s r : ℝ} {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h b : ι → ℝ}

/-- Largest closed convex set compatible with the prescribed finite
support readings. Rows may be redundant for the envelope. -/
def envelope (l : ι → Dual (m+2)) (X : Set (Space (m+2))) :=
  cell l (fun i => supVal X (l i))

omit [Fintype ι] in
theorem envelope_max (hy : PR.Solid Y) (hl : ∀ i, supVal Y (l i) ≤ supVal X (l i)) :
    Y ⊆ envelope l X := fun _ hv i => (sup_mem hy hv (l i)).trans (hl i)

/-- For nested test bodies with equal first variation the second
variation is ordered, hence the normalized energy decreases. -/
theorem nested_energy (ha : PR.Solid A) (hx : PR.Solid X) (hy : PR.Solid Y)
    (hxy : X ⊆ Y) (hlin : BEM.lin A Y = BEM.lin A X) :
    OQ.Q A A Y ≤ OQ.Q A A X := by
  let P := BEM.poly A Y-BEM.poly A X
  have h₀ : P.eval 0=0 := by
    unfold P
    rw [Polynomial.eval_sub,BEM.zero ha hy,BEM.zero ha hx,sub_self]
  have h₁ : P.derivative.eval 0=0 := by
    simpa only [P,Polynomial.derivative_sub,Polynomial.eval_sub,sub_eq_zero,BEM.lin] using hlin
  have hn (t) (ht : t∈Icc (0:ℝ) 1) : 0≤P.eval t := by
    have hax := BBC.sum_solid ha hx
    have hay := BBC.sum_solid ha hy
    simp only [P,Polynomial.eval_sub,BEM.poly,OQ.value ha hay ht,OQ.value ha hax ht,sub_nonneg]
    refine measureReal_mono ?_ (OQ.stable ha hay ht).compact.measure_lt_top.ne
    rintro _ ⟨u,hu,_,⟨_,⟨a,ha',x,hx',rfl⟩,rfl⟩,rfl⟩
    exact ⟨u,hu,_,⟨a+x,Set.add_mem_add ha' (hxy hx'),rfl⟩,rfl⟩
  have hq : BEM.quad A X ≤ BEM.quad A Y := by
    simpa only [P,Polynomial.derivative_sub,Polynomial.eval_sub,sub_nonneg,BEM.quad]
      using BBC.second_sign P h₀ h₁ hn
  rw [BEM.diagonal ha hy,BEM.diagonal ha hx,BEM.cross,BEM.cross,hlin,
    BEM.mixed_self ha hy,BEM.mixed_self ha hx]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hq (by positivity)) _

theorem envelope_data (ha : PR.Solid A) (hx : PR.Solid X)
    (hf : BCW.Facets (NJ.center A z) l h b) :
    PR.Solid (envelope l X) ∧ X ⊆ envelope l X ∧
    (∀ i, supVal (envelope l X) (l i) = supVal X (l i)) ∧
    OQ.Q A A (envelope l X) ≤ OQ.Q A A X := by
  have hc : IsCompact (envelope l X) := by
    obtain ⟨he,⟨y,hy⟩,_⟩ := BDW.geometry hf
    exact NI.compact_any (he ▸ (OP.center_body ha z).compact) hy _
  have hs : X ⊆ envelope l X := envelope_max hx (fun _ => le_rfl)
  have hy : PR.Solid (envelope l X) :=
    ⟨hc,NI.convex _ _,hx.pos.trans_le (measureReal_mono hs hc.measure_lt_top.ne)⟩
  have hv (i : ι) : supVal (envelope l X) (l i) = supVal X (l i) := by
    obtain ⟨x,hx',he,_⟩ := sup_bound hx (l i)
    obtain ⟨y,hy',he',_⟩ := sup_bound hy (l i)
    exact le_antisymm (he'.trans_le (hy' i)) (he.trans_le (sup_mem hy (hs hx') (l i)))
  refine ⟨hy,hs,hv,nested_energy ha hx hy hs ?_⟩
  have he : (fun y => -(-z)+y) '' NJ.center A z = A := by
    ext x
    simp only [neg_neg,NJ.center,mem_image,mem_preimage]
    exact ⟨by rintro ⟨y,hy',rfl⟩; exact hy',fun hx' => ⟨x-z,by simpa using hx',by simp⟩⟩
  have hA := BEG.translate hf (-z)
  rw [he] at hA
  rw [BEM.facets ha hA hy,BEM.facets ha hA hx]
  exact Finset.sum_congr rfl fun i _ => by rw [hv]

/-- The velocity is specified by a finite vector of support numbers.
All rows are tight, but they need not define distinct facets of the test
body. The facet hypotheses apply only to the marked base. -/
def EnvelopeSample (s : ℝ) (A : Set (Space (m+2))) (z : Space (m+2)) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (m+2)) (h b g : ι → ℝ),
    PR.Solid A ∧ z∈A ∧ BCW.Facets (NJ.center A z) l h b ∧ PR.Solid (cell l g) ∧
    (∀ i, supVal (cell l g) (l i)=g i) ∧ 0<OQ.Q A A (cell l g) ∧ 0<r ∧
    r=BCQ.value (BCL.bill s l h g b)/(2*volume.real A)/Real.sqrt (OQ.Q A A (cell l g))

theorem EnvelopeSample.sample (hr : EnvelopeSample s A z r) :
    0<r ∧ ∃ Y, Sample s A Y z r := by
  obtain ⟨ι,hι,l,h,b,g,ha,hz,hf,hy,hg,he,hr,hv⟩ := hr
  have hs : BEY.Sample s A (cell l g) z r :=
    ⟨ι,hι,l,h,b,ha,hz,hy,hf,he,by rw [funext hg]; exact hv⟩
  exact ⟨hr,_,hs,hs.poly,⟨ι,inferInstance,l,g,rfl⟩⟩

/-- The optimizer can replace the velocity body on the same marked base.
The support vector, and hence the full price function, stays fixed.
Positive price rules out collapse to zero energy. -/
theorem envelope_gain (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (ha : PR.Solid A) (hz : z∈A) (hx : PR.Solid X)
    (hf : BCW.Facets (NJ.center A z) l h b) (he : 0<OQ.Q A A X) (hr : 0<r)
    (hv : r=BCQ.value (BCL.bill s l h (fun i => supVal X (l i)) b)/
      (2*volume.real A)/Real.sqrt (OQ.Q A A X)) :
    0<OQ.Q A A (envelope l X) ∧
    ∃ r', r≤r' ∧ EnvelopeSample s A z r' ∧ BEY.Sample s A (envelope l X) z r' := by
  obtain ⟨hy,_,hl,hq⟩ := envelope_data ha hx hf
  let v := BCQ.value (BCL.bill s l h (fun i => supVal X (l i)) b)/(2*volume.real A)
  have hp : 0<v := by
    have hv' : 0<v/Real.sqrt (OQ.Q A A X) := hr.trans_eq hv
    simpa only [div_mul_cancel₀ _ (Real.sqrt_pos.mpr he).ne'] using
      mul_pos hv' (Real.sqrt_pos.mpr he)
  have ht : 0<OQ.Q A A (envelope l X) := by
    refine (OQ.positive ha ha hy).lt_of_ne fun h₀ => ?_
    have hv' := BDP.zero hs ha hz hy hf h₀.symm
    rw [funext hl] at hv'
    have hz' : v=0 := by unfold v; rw [hv',zero_div]
    exact hp.ne' hz'
  let r' := v/Real.sqrt (OQ.Q A A (envelope l X))
  have hu : r≤r' := hv.trans_le
    (div_le_div_of_nonneg_left hp.le (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hq))
  refine ⟨ht,r',hu,⟨ι,inferInstance,l,h,b,_,ha,hz,hf,hy,hl,ht,hr.trans_le hu,rfl⟩,
    ι,inferInstance,l,h,b,ha,hz,hy,hf,ht,?_⟩
  rw [funext hl]

theorem envelope_sample (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (h : BEY.Sample s A X z r) (hr : 0<r) :
    ∃ r', r≤r' ∧ EnvelopeSample s A z r' := by
  obtain ⟨ι,hι,l,w,b,ha,hz,hx,hf,he,hv⟩ := h
  obtain ⟨_,r',hu,hh,_⟩ := envelope_gain hs ha hz hx hf he hr hv
  exact ⟨r',hu,hh⟩

def envelopeRates (m : ℕ) (s : ℝ) : Set ℝ :=
  {r | ∃ (A : Set (Space (m+2))) (z : Space (m+2)), EnvelopeSample s A z r}

theorem envelope_approach (hs : 0<1+((m+2:ℕ):ℝ)*s) (hr : r<BDP.C m s) :
    ∃ t∈envelopeRates m s, r<t := by
  obtain ⟨u,⟨ι,hι,A,X,z,l,w,b,ha,hz,hx,hf,he,hv⟩,hu⟩ :=
    BDP.approach (le_max_left 0 r) (max_lt (BDZ.positive hs) hr)
  obtain ⟨_,t,ht,hs',_⟩ := envelope_gain hs ha hz hx hf he
    ((le_max_left _ _).trans_lt hu) hv
  exact ⟨t,⟨A,z,hs'⟩,((le_max_right _ _).trans_lt hu).trans_le ht⟩

theorem envelope_least (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    IsLUB (envelopeRates m s) (BDP.C m s) := by
  constructor
  · rintro r ⟨A,z,h⟩
    obtain ⟨_,X,hx⟩ := h.sample
    exact BDP.rate_le hs hx.1.rate
  intro r hb
  by_contra! hr
  obtain ⟨t,ht,hu⟩ := envelope_approach hs hr
  exact not_le.mpr hu (hb ht)

theorem envelope_supremum (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    BDP.C m s = sSup (envelopeRates m s) := by
  obtain ⟨u,hu,_⟩ := envelope_approach hs (BDZ.positive hs)
  exact ((envelope_least hs).csSup_eq ⟨u,hu⟩).symm

/-- The same finite parametrization suffices for the local classification:
one can take the envelope separately at every sufficiently late index. -/
def EnvelopeShape (s : ℝ) (K : Set (Space (m+2))) (p : Space (m+2)) : Prop :=
  ∃ (A : ℕ → Set (Space (m+2))) (z : ℕ → Space (m+2)) (r : ℕ → ℝ),
    OQ.Near K A ∧ Tendsto z atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 (BDP.C m s)) ∧
    ∀ j, EnvelopeSample s (A j) (z j) (r j)

theorem envelope_shape_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    EnvelopeShape s A z ↔ Shape s A z := by
  constructor
  · rintro ⟨U,p,R,hU,hp,hR,hh⟩
    choose W hw using fun j => (hh j).sample.2
    exact ⟨U,W,p,R,hU,hp,hR,hw⟩
  rintro ⟨U,V,p,R,hU,hp,hR,hh⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually_const_lt (BDZ.positive hs))
  choose r hr he using fun j => envelope_sample hs (hh (j+N)).1 (hN _ (Nat.le_add_left _ _))
  have ht := tendsto_add_atTop_nat N
  unfold OQ.Near at hU
  refine ⟨fun j => U (j+N),fun j => p (j+N),r,hU.comp ht,hp.comp ht,?_,he⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hR.comp ht) tendsto_const_nhds hr
    (fun j => (envelope_least hs).1 ⟨_,_,he j⟩)

end Planar.BEJ
