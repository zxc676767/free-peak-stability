import PXResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

theorem restore (hX : LH.Body X) (hv : volume.real X=1)
    (hP : LH.Body P) (hm : mixed X P=p) (hr : 0<p+g) (hb : p^2≤g*k)
    (he : MeasurePreserving e volume volume) (hs : M.surface e (move x X))
    (hw : Weight μ w (p+g)) (hbal : M.balanced w) (ht : M.test e w P) :
    ∃ J, PH.Pair X P J p g k := by
  obtain ⟨D,hD,hj⟩ := M.realize_test he hw.rest (M.rest hw hbal hs.1)
  have hu (A) (hA : LH.Body A) : mixed A (P+D) = (p+g)*mixed A X := by
    rw [LH.symm,LH.add hP hD hA,LH.symm P A,LH.symm D A]
    have hi := hj _ hA
    rw [hw.split (M.int (hA.pre e)),← hs.2 _ hA,move_mixed,← ht _ hA] at hi
    linarith only [hi]
  obtain ⟨z,hz⟩ := translate_of_mixed hX (hP.add hD) hv hr hu
  have hsum : P + move z D = (p+g) • X := by
    have he' : P + move z D = move z (P+D) := by
      ext v
      constructor
      · rintro ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨u+v,Set.add_mem_add hu hv,by simp [add_sub_assoc]⟩
      rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
      exact ⟨u,hu,v-z,⟨v,hv,rfl⟩,by simp [add_sub_assoc]⟩
    rw [he',hz,move,image_image]
    simp
  obtain ⟨h₁,h₂⟩ := LH.residuals hX hP (move_body hD z) hv hm hr.le hsum k
  have h₃ : 0 ≤ volume.real P := measureReal_nonneg
  exact ⟨_,hP,move_body hD z,hm,hsum,by linarith only [h₁,h₂,hb,h₃]⟩

theorem peak_data (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L c) :
    0<B (-c) ∧ B (-c)<B c ∧ 0<B c+L (-c) ∧ B c^2≤L (-c)*B (-c) := by
  have hc := OK.at_peak hs (OK.left hs) hq ha
  have hk := (OK.fit hs hq hc).2.1
  have hkp := (one_lt_div hk).mp (OK.aspect_strict hs hq ha).2
  have hp := hk.trans hkp
  have hI := OK.interval_left hs hq ha
  rw [OK.aspect,hc.2.1] at hI
  have hb := (div_le_div_iff₀ hk hp).mp hI.2
  rw [sq]
  refine ⟨hk,hkp,add_pos hp ?_,hb⟩
  exact pos_of_mul_pos_left ((mul_pos hp hp).trans_le hb) hk.le

end Planar.PX
