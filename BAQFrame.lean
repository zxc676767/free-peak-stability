import BAQDef
import IBNResult
import YRShift
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}


variable {e : Space n ≃L[ℝ] Space n} {D : Set (Space n)}

/-- Foot of the secant in the common coordinates, including the entire
offset. It need only belong to the trial, possibly on its boundary. -/
theorem anchor_eq (h : Roots n s u v) (hc : 0≤c) (o w z : Space n) :
    IBN.anchor ((T s u+c)/(T s v+c)) o w z =
      o-z + ((T s u+T s v+2*c)/(T s v-T s u)) • w := by
  let r := (T s u+c)/(T s v+c)
  have hv := add_pos_of_pos_of_nonneg (T_pos s (h.lo.trans h.hi)) hc
  have hh := sub_pos.mpr (T_strict s h.hi)
  have hr : 0<1-r := sub_pos.mpr ((div_lt_one hv).mpr (by linarith only [hh]))
  have he : (1-r)*((T s u+T s v+2*c)/(T s v-T s u))=1+r := by
    unfold r
    field_simp
    ring
  unfold IBN.anchor
  rw [inv_smul_eq_iff₀ hr.ne',smul_add (1-r),smul_smul,he]
  simp only [r,sub_smul,add_smul,one_smul,smul_add,smul_sub]
  abel

theorem alpha_eq (h : Roots n s u v) (hc : 0≤c) (hy : 0<y) :
    2*OP.alpha s u v c y-1 =
    (2*(T s u+c)*(T s v+c)/(T s v-T s u))/(T s y+c) -
      (T s u+T s v+2*c)/(T s v-T s u) := by
  have hh := sub_pos.mpr (T_strict s h.hi)
  have ht := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  unfold OP.alpha OP.bracket
  field_simp
  ring

theorem position {k t : ℝ} (hk : 0<k) (ht : 0<t)
    (r l q j : ℝ) (o w z Z x X : Space n) (hz : Z=o-z+q • w) :
    -(z+(l/t-q) • w)+(o+(k*t)⁻¹ •
        (k • (l • w+j • x+(r-t) • Z)+(k*r) • (-Z+X))) =
      (j/t) • x+(r/t) • X := by
  have hi : (k*t)⁻¹*k=t⁻¹ := by field_simp
  have he : (k*t)⁻¹*(k*r)=r/t := by field_simp;ring
  rw [smul_add (k*t)⁻¹,smul_smul,smul_smul (k*t)⁻¹,hi,he]
  have hl : t⁻¹*l=l/t := by ring
  have hj : t⁻¹*j=j/t := by ring
  have hz' : t⁻¹*(r-t)=r/t-1 := by field_simp
  rw [smul_add t⁻¹,smul_add t⁻¹,smul_smul,smul_smul,smul_smul,hl,hj,hz']
  simp only [sub_smul,one_smul,smul_add,smul_neg]
  rw [hz]
  abel

theorem exists_matches (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f) (he : MeasurePreserving e volume volume)
    (o w z : Space n) (hD : PR.Solid D)
    (hZ : IBN.anchor ((T s u+offsetF s u v f)/(T s v+offsetF s u v f)) o w z ∈ D)
    (a : ℝ) (x : Space n) :
    ∃ g, Matches s u v f g e o w z D a x := by
  let c := offsetF s u v f
  let Z := IBN.anchor ((T s u+c)/(T s v+c)) o w z
  let W := LT.aff e.symm 0 '' NJ.center D Z
  have he' : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  have hW : PR.Solid W := LT.solid_aff he' _ (OP.center_body hD Z)
  have hw : 0∈W := ⟨0,by simpa only [NJ.center,mem_preimage,add_zero] using hZ,
    by simp [LT.aff]⟩
  have hv : volume.real W = volume.real D := by
    unfold W
    rw [LT.volume_aff he',OP.center_vol]
  let d := shift s u v f D
  let k := JGTV.scale s u v f
  let j := Real.sqrt (V.errorV s f)*a
  let l := 2*(T s u+c)*(T s v+c)/(T s v-T s u)
  let q := (T s u+T s v+2*c)/(T s v-T s u)
  let p := e.symm (k • (l • w+j • x+(T (-s) d-c) • Z))
  obtain ⟨g,hg,hm,hM,h₁,h₂⟩ := trial hn hs hf hk hW hw hv p
  refine ⟨g,hg,hm,hM,?_,h₂⟩
  intro y hy hd
  have ht := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  let t := T s y+c
  let r := T s y+T (-s) d
  unfold chart fit
  rw [h₁ y hd,NJ.center_eq]
  unfold W
  rw [NJ.center_eq,BL.shell,BL.shell,← XU.origin_shell,
    BL.shell]
  simp only [image_image,LT.aff,p,map_add,map_smul,e.apply_symm_apply,zero_add]
  apply Set.image_congr
  intro X _
  rw [alpha_eq h hc hy]
  have hrt : T (-s) d-c=r-t := by unfold r t;ring
  rw [hrt]
  exact position (scale_pos hf hk) ht r l q j o w z Z x X (anchor_eq h hc o w z)

end Planar.BAQ
