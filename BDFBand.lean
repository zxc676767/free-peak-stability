import BDFArea
import BDFSlice

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDF
open Dimension ND NP BAP BCF BCW
variable {n : ℕ} {d z u v : ℝ} {F K : Set (Space (n+1))}
  {L : Dual (n+1)} {E : NI.Chart n}
variable {ι : Type} [Fintype ι] {l : ι → Dual (n+1)}
  {h m b : ι → ℝ} {i : ι}


def cone (l : ι → Dual (n+1)) (h b : ι → ℝ) (i : ι) (t : ℝ) :=
  fan (face (NI.cell l (h+t • b)) (l i) (t*b i))

theorem moment (n : ℕ) (huv : u≤v) :
    (∫ r in Icc (0:ℝ) 1 ∩ Icc u v, r^n) =
    ((min 1 (max 0 v))^(n+1) - (min 1 (max 0 u))^(n+1)) / ((n+1:ℕ):ℝ) := by
  rw [Icc_inter_Icc]
  change (∫ r in Icc (max (0:ℝ) u) (min 1 v), r^n) = _
  rcases lt_or_ge v 0 with h|h
  · rw [Icc_eq_empty_of_lt ((min_le_right _ _).trans_lt (h.trans_le (le_max_left _ _))),
      setIntegral_empty,max_eq_left h.le,max_eq_left (huv.trans h.le),sub_self,zero_div]
  rcases lt_or_ge 1 u with h'|h'
  · rw [Icc_eq_empty_of_lt ((min_le_left _ _).trans_lt (h'.trans_le (le_max_right _ _))),
      setIntegral_empty,min_eq_left (h'.le.trans (le_max_right _ _)),
      min_eq_left (h'.le.trans (huv.trans (le_max_right _ _))),sub_self,zero_div]
  have hh := max_le (show (0:ℝ)≤1 from zero_le_one) h'
  have h₀ : max 0 u ≤ min 1 v := le_min hh (max_le h huv)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h₀,
    integral_pow,Nat.cast_succ,max_eq_right h,min_eq_right hh]

theorem band_formula (hk : IsCompact F) (hv : Convex ℝ F) (ha : F.Nonempty)
    (hf : ∀ x∈F, L x=d) (hd : d<0) (he : ∀ x, (E x).1=L x)
    (hj : Jacobian E z) (hz : 0<z) (huv : u≤v) :
    volume.real (fan F ∩ {x | L x/d ∈ Icc u v}) =
    volume.real (tangential E F)/z * (-d) / ((n+1:ℕ):ℝ) *
      ((min 1 (max 0 v))^(n+1) - (min 1 (max 0 u))^(n+1)) := by
  rw [←band,radial hk hv ha hf hd he hj hz,moment n huv]
  ring

theorem band_limit (hk : IsCompact K) (hf : Facets K l h m)
    (hi : h i=0) (hb : b i<0) {u v : ℝ} (huv : u≤v) :
    Tendsto (fun t : ℝ =>
      volume.real (cone l h b i t ∩ {x | l i x/(t*b i) ∈ Icc u v})/t)
      (𝓝[>] (0:ℝ)) (𝓝 (m i * (-b i)/((n+1:ℕ):ℝ) *
        ((min 1 (max 0 v))^(n+1) - (min 1 (max 0 u))^(n+1)))) := by
  obtain ⟨hk',q,o,E,z,ho,hq,hq',hz,hj,he,hm⟩ := hf
  have hK : K=NI.cell l h := Set.ext hk'
  subst K
  let A : NN.Frame (l i) := ⟨E i,he i,z i,hz i,hj i⟩
  have hfacet : NI.Facet l h i := ⟨q i,hq i,hq' i⟩
  have hl := ((((area_limit hk hfacet A b).div_const (z i)).mul_const (-b i)).div_const
      ((n+1:ℕ):ℝ)).mul_const ((min 1 (max 0 v))^(n+1) - (min 1 (max 0 u))^(n+1))
  rw [hm i]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,NN.facet_near A hfacet b] with t ht ht'
  change 0<t at ht
  have hte : (h+t • b) i=t*b i := by simp [hi]
  have hneg : (h+t • b) i<0 := hte.trans_lt (mul_neg_of_pos_of_neg ht hb)
  have hc := compact_moving (NI.compact_any hk ho (h+t • b)) i
  have hv := convex_moving l (h+t • b) i
  have hu := nonempty_moving ht'
  have hL : ∀ x∈moving l (h+t • b) i, l i x=(h+t • b) i := fun _ hx => hx.2
  have heq := band_formula hc hv hu hL hneg (he i) (hj i) (hz i) huv
  rw [cone,←hte,←moving,heq,hte]
  change volume.real (tangential (E i) (moving l (h+t • b) i))/z i * (-b i) /
    ((n+1:ℕ):ℝ) * _ = _
  apply (eq_div_iff ht.ne').mpr
  ring

end Planar.BDF
