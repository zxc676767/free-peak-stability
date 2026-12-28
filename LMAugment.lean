import LJBeam
import LMMeasure
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

open LJ
variable {A B : Set (E n)}
variable (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B) (cb : Convex ℝ B)
    (h : base A = base B) (va : volume.real A = 1)

theorem add_mass (A : Set (Z n)) {F J : Z n → ℝ}
    (hc : IsCompact A) (hf : IntegrableOn F A) (hj : IntegrableOn J A) (t : ℝ) :
    (∫ x in A, (F x+t)+J x) = (∫ x in A, F x+J x)+volume.real A*t := by
  have hi : IntegrableOn (fun _ : Z n => t) A :=
    integrableOn_const.mpr (Or.inr hc.measure_lt_top)
  simp_rw [add_right_comm (F _) t]
  have hs : IntegrableOn (fun x => F x+J x) A := hf.add hj
  rw [integral_add hs hi,setIntegral_const,smul_eq_mul]

include ha ca hb cb h va

theorem augmented (hr : 0≤r) (he : volume.real (base A)*r = 1-volume.real B) :
    Pair ⟨base A,base_compact ha,base_convex ca,base_pos ha ca va⟩
      (hi A) (lo A) (fun x => hi B x+r) (lo B)
      (fun x => hi (middle A B) x+r/2) (lo (middle A B)) := by
  have hm := middle_compact ha hb
  have cm := middle_convex ca cb
  have hs := middle_base ca h
  have ht (t : ℝ) : IntegrableOn (fun _ : Z n => t) (base A) :=
    integrableOn_const.mpr (Or.inr (base_compact ha).measure_lt_top)
  have hd := intHi hb
  have hx := intHi hm
  rw [← h] at hd
  rw [hs] at hx
  refine ⟨?_,midLo ha ca hb cb h,?_,?_,?_,intHi ha,intLo ha,
    hd.add (ht r),?_,hx.add (ht (r/2)),?_,(area ha ca).trans va,?_⟩
  · intro x px y py
    linarith only [midHi ha ca hb cb h x px y py]
  · have hp := concaveHi hm cm
    rw [hs] at hp
    refine ⟨base_convex ca,?_⟩
    intro x px y py a b ha' hb' e
    have hi' := hp.2 px py ha' hb' e
    simp only [smul_eq_mul] at hi' ⊢
    linarith only [hi',congrArg (fun t => t*r) e]
  · have hp := concaveLo hm cm
    rw [hs] at hp
    exact hp
  · intro x px
    have hh := edge hm (x:=x) (hs.symm ▸ (show x ∈ base A from px))
    linarith only [hh,hr]
  · have hp := intLo hb
    rw [← h] at hp
    exact hp
  · have hp := intLo hm
    rw [hs] at hp
    exact hp
  · change (∫ x in base A, (hi B x+r)+lo B x) = 1
    have hj := intLo hb
    have hl := area hb cb
    rw [← h] at hj hl
    rw [add_mass _ (base_compact ha) hd hj,hl,he]
    ring

end Planar.LM
