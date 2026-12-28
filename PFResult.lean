import ODMass

/-! Identification of the radial first variation with mixed area.
The second set may be a point or a segment. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Classical Pointwise
namespace Planar.PF
open Dimension NP NJ LD LY OD LP KL.Plane
variable {P A X₀ : Set (Space 2)} {z : Space 2} {t : ℝ}

theorem support_max (hp : LH.Body P) (p : Dual 2) :
    ∃ x ∈ P, supVal P p = p x ∧ ∀ y ∈ P, p y ≤ p x :=
  hp.compact.exists_sSup_image_eq_and_ge hp.nonempty p.continuous.continuousOn

theorem support_smul (hp : LH.Body P) (p : Dual 2) (ht : 0 ≤ t) :
    supVal P (t • p) = t*supVal P p := by
  obtain ⟨x,hx,he,hm⟩ := support_max hp p
  obtain ⟨y,hy,hf,hn⟩ := support_max hp (t • p)
  rw [he,hf]
  exact le_antisymm (mul_le_mul_of_nonneg_left (hm _ hy) ht) (hn _ hx)

theorem support_sum (ha : LH.Body A) (hp : LH.Body P) (ht : 0 ≤ t) (p : Dual 2) :
    supVal (A+t • P) p = supVal A p + t*supVal P p := by
  obtain ⟨x,hx,he,hm⟩ := support_max ha p
  obtain ⟨y,hy,hf,hn⟩ := support_max hp p
  rw [he,hf]
  apply IsGreatest.csSup_eq
  refine ⟨⟨x+t • y,Set.add_mem_add hx (Set.smul_mem_smul_set hy),?_⟩,?_⟩
  · rw [map_add,map_smul,smul_eq_mul]
  rintro _ ⟨_,⟨a,ha',_,⟨b,hb',rfl⟩,rfl⟩,rfl⟩
  rw [map_add,map_smul,smul_eq_mul]
  exact add_le_add (hm _ ha') (mul_le_mul_of_nonneg_left (hn _ hb') ht)

theorem slice_support (G : Profile₂) (hp : LH.Body P) (ht : 0 ≤ t) :
    OD.slice G t (supVal P) = G.body + t • P := by
  have ha := LH.thick (solid G) (hp.smul t)
  ext x
  constructor
  · intro hx
    apply NL.from_ht ha
    intro p
    change p x ≤ supVal (G.body+t • P) p
    rw [support_sum (LH.body (solid G)) hp ht]
    exact hx p
  intro hx p
  rw [← support_sum (LH.body (solid G)) hp ht]
  exact sup_mem ha hx p

theorem constant_sweep (hp : LH.Body P) :
    Sweep (fun _ => supVal P) (supVal P) :=
  ⟨fun _ => sup_cont hp.compact,fun _ p _ ht => support_smul hp p ht.le,
    fun _ _ _ _ hh => ((sup_cont hp.compact).tendsto _).comp hh⟩

theorem variation_support (G : Profile₂) (hp : LH.Body P) :
    variation G (supVal P) = 2*mixed G.body P := by
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hd : ∀ j, 0 < δ j := by intro j; unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hg : closeTo G (fun _ => G) := by
    unfold closeTo
    simp only [hausdorffDist_self_zero]
    exact tendsto_const_nhds
  have hv := Sweep.mass_limit hg hd ht (constant_sweep hp)
  apply tendsto_nhds_unique hv
  have he := (ht.mul_const (volume.real P)).const_add (2*mixed G.body P)
  rw [zero_mul,add_zero] at he
  refine he.congr' (Eventually.of_forall fun j => ?_)
  change 2*mixed G.body P+δ j*volume.real P =
    (volume.real (OD.slice G (δ j) (supVal P))-volume.real G.body)/δ j
  rw [slice_support G hp (hd j).le,LH.increment (LH.body (solid G)) hp (hd j).le,
    eq_div_iff (hd j).ne']
  ring

theorem variation_mixed (hk : PR.Solid X₀) (hz : z∈interior X₀) (hp : LH.Body P) :
    variation (prof hk hz) (supVal P) = 2*mixed X₀ P := by
  have he : (prof hk hz).body = move z X₀ := by
    change center _ _ = _
    rw [center_eq,move]
    simp only [sub_eq_add_neg,add_comm (-z)]
  rw [variation_support _ hp,he,LH.symm (move _ _),move_mixed,LH.symm]

theorem variation_linear (G : Profile₂) (x : Space 2) :
    variation G (fun p => p x) = 0 := by
  have hp : LH.Body ({x} : Set (Space 2)) :=
    ⟨isCompact_singleton,convex_singleton _,singleton_nonempty _⟩
  have he : supVal {x} = fun p : Dual 2 => p x := by
    funext p
    simp [supVal]
  have h₀ : move x {x} = (0 : Set (Space 2)) := by
    simp [move,show (0 : Set (Space 2)) = {(0:Space 2)} from rfl]
  rw [← he,variation_support G hp,← move_mixed _ _ x,h₀,mixed,add_zero]
  simp [show (0 : Set (Space 2)) = {(0:Space 2)} from rfl,Measure.real]

theorem variation_self (G : Profile₂) :
    variation G (supVal G.body) = 2*volume.real G.body := by
  rw [variation_support G (LH.body (solid G)),LH.diag (solid G)]

theorem variation_base (hk : PR.Solid X₀) (hz : z∈interior X₀) :
    variation (prof hk hz) (supVal X₀) = 2*volume.real X₀ := by
  rw [variation_mixed hk hz (LH.body hk),LH.diag hk]

end Planar.PF
