import OPAngular
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

theorem center_id (K : Set (Space n)) : center K 0 = K := by ext x;simp [NJ.center]

theorem loss_hom (A B C : Set (Space n)) (x : Space n) (ht : 0<t) :
    loss A B C (t • x)=loss A B C x := by
  simp only [loss,reach,gauge_smul_of_nonneg ht.le,smul_eq_mul,mul_inv_rev,
    ← add_mul,← mul_assoc,inv_mul_cancel_right₀ ht.ne']

variable [Nontrivial (Space n)]

omit [Nontrivial (Space n)] in
theorem touch_iff (hk : PR.Solid K) (h₀ : 0∈interior K) (ht : 0<t) :
    LD.Contact (prof hk h₀) ω p ↔ Touch K (t • ω.1) p := by
  change (p ∈ KY.bodyPolar (center K 0) ∧ (gauge (center K 0) ω.1)⁻¹ * p ω.1=1) ↔ _
  rw [center_id]
  have hg := gauge_good hk h₀ (dir_nz ω)
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨smul_ne_zero ht.ne' (dir_nz _),le_antisymm ?_
      (he.symm.trans_le (ray_le hk h₀ (dir_nz _) p)),?_⟩
    · obtain ⟨x,hx,hx',_⟩ := sup_bound hk p
      exact hx'.trans_le (hp _ hx)
    rw [map_smul,gauge_smul_of_nonneg ht.le,smul_eq_mul,smul_eq_mul]
    have he' := congrArg (fun u : ℝ => gauge K ω.1*u) he
    simp only [mul_inv_cancel_left₀ hg.ne',mul_one] at he'
    rw [he']
  intro hp
  refine ⟨fun x hx => (sup_mem hk hx p).trans_eq hp.support,?_⟩
  have h := hp.eq
  rw [map_smul,gauge_smul_of_nonneg ht.le,smul_eq_mul,smul_eq_mul] at h
  rw [mul_left_cancel₀ ht.ne' h,inv_mul_cancel₀ hg.ne']

omit [Nontrivial (Space n)] in
theorem meas_nu (hk : PR.Solid K) (h₀ : 0∈interior K) :
    AEMeasurable (nu K 0) (σ n) := by
  unfold nu
  simp only [dif_pos (And.intro hk h₀)]
  exact norm_meas _

omit [Nontrivial (Space n)] in
theorem unique_nu (hk : PR.Solid K) (h₀ : 0∈interior K) :
    ∀ᵐ ω ∂σ n, ∀ t : ℝ, 0<t → Unique K (t • ω.1) (nu K 0 ω) := by
  filter_upwards [LD.normal_ae (prof hk h₀)] with ω hω t ht
  rw [nu,dif_pos (And.intro hk h₀)]
  exact ⟨(touch_iff hk h₀ ht).mp hω.1,fun _ h => hω.2 _ ((touch_iff hk h₀ ht).mpr h)⟩

theorem unique_lift (hk : PR.Solid K) (h₀ : 0∈interior K) :
    ∀ᵐ x ∂volume, Unique K x (nu K 0 (dir x)) := by
  apply through
  filter_upwards [unique_nu hk h₀] with ω hω t ht
  rw [dir_smul ω ht]
  exact hω t ht

theorem tendsto_lift {C : ℕ → Set (Space n)}
    (hk : PR.Solid K) (h₀ : 0∈interior K) (hc : ∀ j, PR.Solid (C j))
    (hz : ∀ j, 0∈interior (C j))
    (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, Tendsto (fun j => nu (C j) 0 (dir x)) atTop (𝓝 (nu K 0 (dir x))) := by
  let J := prof hk h₀
  let H := fun j => prof (hc j) (hz j)
  have hh : LD.closeTo J H := by
    change Tendsto (fun j => hausdorffDist (center K 0) (center (C j) 0)) atTop (𝓝 0)
    simpa only [center_id] using hd
  apply through
  filter_upwards [LD.normal_ae J,LD.close_radial hh,ae_all_iff.mpr (fun j => LD.normal_ae (H j))]
    with ω hω hr hj t ht
  have ht' := LD.contact_tendsto hh hr (fun j => (hj j).1) hω.2
  simp only [dir_smul ω ht,nu,dif_pos (And.intro hk h₀),dif_pos (And.intro (hc _) (hz _))]
  exact ht'

end Planar.OP
