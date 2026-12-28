import OPMass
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

open JS LV
variable {w : Space n}

abbrev mid (A B : Set (Space n)) := mix A B (1/2)
abbrev half (x y : Space n) := (1/2:ℝ) • x + (1/2:ℝ) • y

theorem mem_mid : x∈mid A B ↔ ∃ a∈A, ∃ b∈B, half a b=x := by
  rw [mid,mix,show (1:ℝ)-1/2=1/2 by norm_num]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)

theorem mid_mem (hx : x∈A) (hy : y∈B) : half x y ∈ mid A B :=
  mem_mid.mpr ⟨x,hx,y,hy,rfl⟩

theorem mid_vol (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (ha' : 1 ≤ volume.real A) (hb' : 1 ≤ volume.real B) :
    1≤volume.real (mid A B) := by
  have hc : IsCompact (mid A B) := (ha.compact.smul _).add (hb.compact.smul _)
  have hv : Convex ℝ (mid A B) := (ha.convex.smul _).add (hb.convex.smul _)
  have hm := ND.bm hn ha.compact hb.compact hc ha.convex hb.convex hv ha.pos hb.pos
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1-1/2 by norm_num) (by ring)
    (fun x hx y hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
  have ha₁ := Real.one_le_rpow ha' (show 0≤1/(n:ℝ) by positivity)
  have hb₁ := Real.one_le_rpow hb' (show 0≤1/(n:ℝ) by positivity)
  have hh := one_le_pow₀ (n:=n) (show 1≤volume.real (mid A B)^(1/(n:ℝ)) by linarith only [ha₁,hb₁,hm])
  rwa [CX.rroot measureReal_nonneg hn] at hh

theorem center_vol (K : Set (Space n)) (z : Space n) :
    volume.real (NJ.center K z)=volume.real K := by
  rw [Measure.real,NJ.center,measure_preimage_add]
  rfl

theorem center_body (h : PR.Solid K) (z : Space n) : PR.Solid (NJ.center K z) :=
  ⟨center_compact h z,h.convex.translate_preimage_right z,(center_vol _ _).symm ▸ h.pos⟩

theorem center_sup (h : PR.Solid K) (z : Space n) (p : Dual n) :
    supVal (NJ.center K z) p = supVal K p - p z := by
  obtain ⟨x,hx,he,_⟩ := sup_bound h p
  obtain ⟨y,hy,hf,_⟩ := sup_bound (center_body h z) p
  have hu := sup_mem h (show z+y∈K from hy) p
  have hv := sup_mem (center_body h z) (show x-z∈NJ.center K z by
    change z+(x-z)∈K;simpa using hx) p
  rw [map_add] at hu
  rw [map_sub] at hv
  linarith only [he,hf,hu,hv]

def blend (A C : Set (Space n)) (z w : Space n) :=
  mid (NJ.center A (z+w)) (NJ.center C z)

theorem blend_vol (hn : 0<n) (ha : PR.Solid A) (hc : PR.Solid C)
    (ha' : volume.real A=1) (hc' : 1 ≤ volume.real C) (z w : Space n) :
    1≤volume.real (blend A C z w) :=
  mid_vol hn (center_body ha _) (center_body hc _) (by rw [center_vol,ha'])
    (by rw [center_vol];exact hc')

theorem blend_body (hn : 0<n) (ha : PR.Solid A) (hc : PR.Solid C)
    (ha' : volume.real A=1) (hc' : 1 ≤ volume.real C) (z w : Space n) :
    PR.Solid (blend A C z w) :=
  LT.mix_solid (center_body ha _) (center_body hc _) (blend_vol hn ha hc ha' hc' _ _)

theorem blend_mid (hc : PR.Solid C) (hm : C=mid A B) (z w : Space n) :
    NJ.center C z = mid (blend A C z w) (blend B C z (-w)) := by
  have h₀ : NJ.center C z = mid (NJ.center A (z+w)) (NJ.center B (z+-w)) := by
    ext x
    rw [mem_mid]
    change z+x∈C ↔ _
    rw [hm,mem_mid]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      refine ⟨a-(z+w),?_,b-(z+-w),?_,?_⟩
      · change z+w+(a-(z+w))∈A;simpa using ha
      · change z+-w+(b-(z+-w))∈B;simpa using hb
      rw [show half (a-(z+w)) (b-(z+-w))=half a b-z by unfold half;module,he]
      abel
    rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨z+w+a,ha,z+-w+b,hb,by unfold half;module⟩
  let G := NJ.center C z
  have hg := (center_body hc z).convex
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := mem_mid.mp (h₀ ▸ hx)
    refine mem_mid.mpr ⟨half a x,mid_mem ha hx,half b x,mid_mem hb hx,?_⟩
    rw [show half (half a x) (half b x)=half (half a b) x by unfold half;module,he]
    unfold half
    module
  intro hxx
  obtain ⟨_,ha,_,hb,rfl⟩ := mem_mid.mp hxx
  obtain ⟨a,ha₁,x,hx,rfl⟩ := mem_mid.mp ha
  obtain ⟨b,hb₁,y,hy,rfl⟩ := mem_mid.mp hb
  have hm' : half a b ∈ G := by unfold G;rw [h₀];exact mid_mem ha₁ hb₁
  rw [show half (half a x) (half b y)=half (half a b) (half x y) by unfold half;module]
  have h' (x y : Space n) (hx : x∈G) (hy : y∈G) : half x y∈G :=
    hg hx hy (by norm_num) (by norm_num) (by norm_num)
  exact h' _ _ hm' (h' _ _ hx hy)

end Planar.OP
