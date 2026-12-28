import IBFLine
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

variable {D : Set (Dual n)}

/-- Points sharing a support plane with p, with supporting functional in D.
No assumption of flat faces, finite normal image or smoothness. -/
def patch (K : Set (Space n)) (p : Space n) (D : Set (Dual n)) :=
  {x ∈ K | ∃ ℓ ∈ D, ℓ ∈ bodyPolar K ∧ ℓ p=1 ∧ ℓ x=1}

theorem patch_compact (hk : IsCompact K) (h₀ : 0∈interior K)
    (hD : IsClosed D) (p : Space n) : IsCompact (patch K p D) := by
  let L := (bodyPolar K ∩ D) ∩ {ℓ : Dual n | ℓ p=1}
  have hc : IsCompact L :=
    ((bodyPolar_compact h₀).inter_right hD).inter_right
      (isClosed_eq (show Continuous (fun ℓ : Dual n => ℓ p) by fun_prop) continuous_const)
  let F := {z : Space n × Dual n | z.2 z.1 = 1}
  have hf : IsClosed F := isClosed_eq (show Continuous
    (fun z : Space n × Dual n => z.2 z.1) by fun_prop) continuous_const
  have he : patch K p D = Prod.fst '' ((K ×ˢ L) ∩ F) := by
    ext x
    constructor
    · rintro ⟨hx,ℓ,hD',hl,hp,he⟩
      exact ⟨(x,ℓ),⟨⟨hx,⟨⟨hl,hD'⟩,hp⟩⟩,he⟩,rfl⟩
    rintro ⟨⟨x,ℓ⟩,⟨⟨hx,⟨⟨hl,hD'⟩,hp⟩⟩,he⟩,rfl⟩
    exact ⟨hx,ℓ,hD',hl,hp,he⟩
  rw [he]
  exact ((hk.prod hc).inter_right hf).image continuous_fst

def cut (p : Space n) (a : ℝ) (x : Space n) := (1-a) • p + a • x

theorem cut_continuous (p : Space n) (a : ℝ) : Continuous (cut p a) := by
  unfold cut
  fun_prop

theorem cut_patch (hc : Convex ℝ K) (hp : p ∈ K) (ha : a ∈ Icc (0:ℝ) 1) :
    cut p a '' patch K p D ⊆ patch K p D := by
  rintro _ ⟨x,⟨hx,ℓ,hl,hl',he,hx'⟩,rfl⟩
  exact ⟨hc hp hx (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a),ℓ,hl,hl',he,
    by simp [cut,map_add,map_smul,he,hx']⟩

theorem cut_patch_eq (hc : Convex ℝ K) (hp : p ∈ K) (ha : a ∈ Ioc (0:ℝ) 1) :
    cut p a '' patch K p D = patch K p D ∩ (cut p a '' K) := by
  refine le_antisymm (Set.subset_inter (cut_patch hc hp ⟨ha.1.le,ha.2⟩)
    (Set.image_mono (fun _ hx => hx.1))) ?_
  rintro _ ⟨⟨_,ℓ,hl,hl',he,hx'⟩,x,hx,rfl⟩
  refine ⟨x,⟨hx,ℓ,hl,hl',he,?_⟩,rfl⟩
  simp only [cut,map_add,map_smul,smul_eq_mul,he,mul_one] at hx'
  apply mul_left_cancel₀ ha.1.ne'
  linarith

private def height (K : Set (Space n)) (x : Space n) :=
  sSup ((fun ℓ : Dual n => ℓ x) '' bodyPolar K)

private theorem patch_height (hx : x ∈ patch K p D) (ht : 0 ≤ t) :
    height K (t • x)=t := by
  obtain ⟨hx,ℓ,_,hl,_,he⟩ := hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨ℓ,hl,by simp [he]⟩,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  simp only [map_smul,smul_eq_mul]
  exact mul_le_of_le_one_right ht (hm _ hx)

private theorem cone_support (hx : x ∈ NI.cone (patch K p D)) (hl : ℓ ∈ bodyPolar K)
    (he : ℓ p=1) :
    (∀ m ∈ bodyPolar K, m x ≤ height K x) ∧
      ∃ m ∈ bodyPolar K, m p=1 ∧ m x=height K x := by
  rcases hx with rfl | ⟨t,ht,y,hy,rfl⟩
  · have ho : height K 0=0 := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨ℓ,hl,map_zero _⟩,?_⟩
      rintro _ ⟨m,_,rfl⟩
      simp
    rw [ho]
    exact ⟨fun m _ => le_of_eq (map_zero _), ℓ,hl,he,map_zero _⟩
  rw [patch_height hy ht.1]
  obtain ⟨hy,m,_,hm,hm',hm''⟩ := hy
  refine ⟨fun v hv => ?_,m,hm,hm',by simp [hm'']⟩
  rw [map_smul,smul_eq_mul]
  exact mul_le_of_le_one_right ht.1 (hv _ hy)

private theorem height_add (hx : x ∈ NI.cone (patch K p D))
    (hy : x+t • p ∈ NI.cone (patch K p D)) (hl : ℓ ∈ bodyPolar K) (he : ℓ p=1) :
    height K (x+t • p) = height K x + t := by
  obtain ⟨h₁,m,hm,hm',hm''⟩ := cone_support hx hl he
  obtain ⟨h₂,v,hv,hv',hv''⟩ := cone_support hy hl he
  have h := h₂ m hm
  simp only [map_add,map_smul,smul_eq_mul,hm',hv',hm'',mul_one] at h hv''
  exact le_antisymm (hv''.symm.trans_le (add_le_add (h₁ v hv) le_rfl)) h

private def disp (K : Set (Space n)) (a : ℝ) (x : Space n) := (a-1)*height K x

private theorem move_cut (hc : Convex ℝ K) (hp : p ∈ K)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ patch K p D) (ht : 0 ≤ t) :
    move p (disp K a) (t • cut p a x) = a • (t • x) := by
  have hs := patch_height (cut_patch hc hp ha ⟨x,hx,rfl⟩) ht
  rw [move,disp,hs,cut,smul_add,smul_smul,smul_smul,smul_smul,add_right_comm,← add_smul,
    show t*(1-a)+(a-1)*t=0 by ring,zero_smul,zero_add,mul_comm t]

private theorem move_cone (hc : Convex ℝ K) (hp : p ∈ K) (ha : a ∈ Icc (0:ℝ) 1)
    (hsub : A ⊆ patch K p D) (hs : A.Nonempty) :
    move p (disp K a) '' NI.cone (cut p a '' A) = a • NI.cone A := by
  obtain ⟨v,hv⟩ := hs
  have ho := move_cut hc hp ha (hsub hv) (le_refl (0:ℝ))
  simp only [zero_smul,smul_zero] at ho
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases hy with rfl | ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
    · exact ⟨0,Or.inl rfl,by simp only [smul_zero,ho]⟩
    exact ⟨_,Or.inr ⟨t,ht,x,hx,rfl⟩,(move_cut hc hp ha (hsub hx) ht.1).symm⟩
  rintro ⟨y,hy,rfl⟩
  rcases hy with rfl | ⟨t,ht,x,hx,rfl⟩
  · exact ⟨0,Or.inl rfl,by simp only [smul_zero,ho]⟩
  exact ⟨_,Or.inr ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩,move_cut hc hp ha (hsub hx) ht.1⟩

private theorem cone_sub (h : A ⊆ B) : NI.cone A ⊆ NI.cone B := by
  rintro _ (rfl | ⟨t,ht,y,hy,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨t,ht,y,h hy,rfl⟩

/-- Volume scaling for a union of common support patches.
The multiplier comes from a one-dimensional slice calculation. -/
theorem cone_cut_mass_sub (hn : 0<n) (hc : Convex ℝ K) (hp : p∈K)
    (h : IsCompact A) (hsub' : A ⊆ patch K p D) (ha : a ∈ Ioc (0:ℝ) 1) :
    volume.real (NI.cone (cut p a '' A)) =
      a^(n-1) * volume.real (NI.cone A) := by
  letI : NeZero n := ⟨hn.ne'⟩
  rcases A.eq_empty_or_nonempty with hem | hs
  · simp [hem,show (NI.cone (∅ : Set (Space n))) = {0} by ext x; simp [NI.cone],
      Measure.real]
  obtain ⟨x,hx⟩ := id hs
  obtain ⟨_,ℓ,_,hl,he,_⟩ := hsub' hx
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hA := NI.compact_cone (h.image (cut_continuous p a))
  have he' := move_cone hc hp ha' hsub' hs
  have hB := ((NI.compact_cone h).image (show Continuous (fun x : Space n => a • x)
    by fun_prop)).measurableSet
  have hsub := cone_sub ((Set.image_mono hsub').trans (cut_patch hc hp ha'))
  have hm := move_mass (f:=disp K a) he ha.1.le hA.measurableSet
    (by rw [he']; exact hB) (by
      intro y hy t ht
      rw [disp, disp, height_add (hsub hy) (hsub ht) hl he, mul_add])
  rw [he'] at hm
  have hw := congrArg ENNReal.toReal hm
  rw [← Measure.real_def, NI.smul_volume _ ha.1.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1.le,← Measure.real_def] at hw
  apply mul_left_cancel₀ ha.1.ne'
  rw [← hw, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

theorem cone_cut_mass (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (hD : IsClosed D) (ha : a ∈ Ioc (0:ℝ) 1) :
    volume.real (NI.cone (cut p a '' patch K p D)) =
      a^(n-1) * volume.real (NI.cone (patch K p D)) :=
  cone_cut_mass_sub hn hk.convex hp (patch_compact hk.compact h₀ hD p) (Subset.refl _) ha

end Planar.IBF
