import NIBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

/-- The image of a finite family of constraints stabilizes on a short
ray. In particular the statement does not require simple vertices. -/
theorem face_closed (hk : IsCompact (cell L (h+w))) (hw : ∀ i, 0≤w i) (I : Set ι) :
    IsClosed {t : ℝ | t∈Icc (0:ℝ) 1 ∧ (face L (h+t • w) I).Nonempty} := by
  let A : Set (ℝ × Space n) := {p | ∀ i, L i p.2 ≤ h i+p.1*w i}
  let B : Set (ℝ × Space n) := {p | ∀ i∈I, L i p.2 = h i+p.1*w i}
  have ha : IsClosed A := by
    unfold A
    rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hb : IsClosed B := by
    unfold B
    rw [setOf_forall]
    exact isClosed_iInter fun i => by
      rw [setOf_forall]
      exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  have he : {t : ℝ | t∈Icc (0:ℝ) 1 ∧ (face L (h+t • w) I).Nonempty} =
      Prod.fst '' ((Icc (0:ℝ) 1 ×ˢ cell L (h+w)) ∩ (A ∩ B)) := by
    ext t
    constructor
    · rintro ⟨ht,x,hx,hx'⟩
      refine ⟨(t,x),⟨⟨ht,?_⟩,hx,hx'⟩,rfl⟩
      intro i
      exact (hx i).trans (add_le_add le_rfl (mul_le_of_le_one_left (hw i) ht.2))
    rintro ⟨⟨t,x⟩,⟨⟨ht,_⟩,hx,hx'⟩,rfl⟩
    exact ⟨ht,x,hx,hx'⟩
  rw [he]
  exact (((isCompact_Icc.prod hk).inter_right (ha.inter hb)).image continuous_fst).isClosed

def reach (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (I : Set ι) :=
  (face L h I).Nonempty

theorem reach_scale (hr : reach L h I) (ht : 0 ≤ t) : reach L (t • h) I := by
  obtain ⟨x,hx,he⟩ := hr
  refine ⟨t • x,smul_mem hx ht,?_⟩
  intro i hi
  rw [map_smul,he i hi]
  rfl

theorem reach_mid (hx : reach L h I) (hy : reach L (h+t • w) I)
    (ht : 0<t) (hs : s∈Icc (0:ℝ) t) : reach L (h+s • w) I := by
  obtain ⟨x,hx,he⟩ := hx
  obtain ⟨y,hy,hf⟩ := hy
  have hd := div_nonneg hs.1 ht.le
  have hu := sub_nonneg.mpr ((div_le_one ht).mpr hs.2)
  have eq (i) : (1-s/t)*h i+s/t*(h+t • w) i=(h+s • w) i := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  refine ⟨(1-s/t) • x + (s/t) • y,?_,?_⟩
  · intro i
    rw [map_add,map_smul,map_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) hu)
      (mul_le_mul_of_nonneg_left (hy i) hd)).trans_eq (eq i)
  intro i hi
  rw [map_add,map_smul,map_smul,he i hi,hf i hi]
  exact eq i

theorem stable (hk : IsCompact (cell L (h+w))) (hw : ∀ i, 0≤w i) (I : Set ι) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a∈Ioc (0:ℝ) t, reach L (h+a • w) I →
      reach L h I ∧ reach L (h+t • w) I := by
  by_cases hm : reach L h I
  · by_cases hu : ∃ u>(0:ℝ), reach L (h+u • w) I
    · obtain ⟨u,hu,hr⟩ := hu
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with t ht ht'
      exact fun _ _ _ => ⟨hm,reach_mid hm hr hu ⟨le_of_lt ht,le_of_lt ht'⟩⟩
    exact Eventually.of_forall fun _ a ha hr => (hu ⟨a,ha.1,hr⟩).elim
  have hp : (0:ℝ) ∈ {t : ℝ | t∈Icc (0:ℝ) 1 ∧ (face L (h+t • w) I).Nonempty}ᶜ := by
    intro h
    apply hm
    simpa only [zero_smul,add_zero] using h.2
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((face_closed hk hw I).isOpen_compl.mem_nhds hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht'
  intro a ha he
  have hg : a ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha.1]
    exact ha.2.trans_lt ht
  exact (hb hg ⟨⟨ha.1.le,ha.2.trans (le_of_lt ht')⟩,he⟩).elim

end Planar.NI
