import NCLimits
import NLTV
import NLPair
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def attainable (n : ℕ) (s u v ε : ℝ) : Set ℝ :=
  insert 0 {z | ∃ A B : Set (Space n), Pair s u v A B ∧
    V.errorV s (build s u v A B) ≤ ε ∧ FP.dist s (build s u v A B) = z}

def two (n : ℕ) (s u v ε : ℝ) := sSup (attainable n s u v ε)

theorem admissible (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {ε : ℝ} (hε : 0≤ε) :
    0 ≤ two n s u v ε ∧ two n s u v ε ≤ FP.modulus n s ε ∧
      (∀ A B : Set (Space n), Pair s u v A B →
       V.errorV s (build s u v A B) ≤ ε → FP.dist s (build s u v A B) ≤ two n s u v ε) := by
  have hb : ∀ g : Space n → ℝ, Law s g → V.errorV s g ≤ ε →
      FP.dist s g ≤ FP.modulus n s ε := by
    intro g hg he
    refine le_csSup ?_ ⟨g,hg,he,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨f,hf,_,rfl⟩
    exact JGTV.dist_le_one hf hn hs
  have ha : FP.modulus n s ε ∈ upperBounds (attainable n s u v ε) := by
    rintro _ (rfl|⟨A,B,hp,he,rfl⟩)
    · obtain ⟨g,hg,_,hm,_⟩ := (BL.endpoints hn hs one_pos).2
      have hz : V.errorV s g=0 := sub_eq_zero.mpr ((hg.var_sharp hn hs).2.mpr hm).symm
      exact (FP.bounds hg hn hs).1.trans (hb g hg (hz.le.trans hε))
    · exact hb _ (hp.recovery hn hs h.lo h.hi).1 he
  have he : 0∈attainable n s u v ε := Or.inl rfl
  exact ⟨le_csSup ⟨_,ha⟩ he,csSup_le ⟨_,he⟩ (fun _ hx => ha hx),
    fun A B hp hc => le_csSup ⟨_,ha⟩ (Or.inr ⟨A,B,hp,hc,rfl⟩)⟩

theorem local_energy (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ f in near n s, slack s u v f + V.errorV s (recon s u v f) ≤ (1+δ)*V.errorV s f := by
  filter_upwards [near_data n s,(isLittleO_iff.mp (exact_energy hn hs h)) hδ] with f hf he
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le] at he
  linarith only [(le_abs_self _).trans he]

theorem sandwich (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∀ δ>0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      two n s u v ε ≤ FP.modulus n s ε ∧
      FP.modulus n s ε ≤ two n s u v ((1+δ)*ε) + C*ε := by
  obtain ⟨C,hC,hb⟩ := NL.near_bound hn hs h
  refine ⟨C,hC,?_⟩
  intro δ hδ
  obtain ⟨ρ,hρ,he⟩ := near_iff.mp (hb.and (local_energy hn hs h hδ))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with ε hε he'
  have hp : 0<ε := hε
  have hη : 0<(1+δ)*ε := by positivity
  have hd := admissible hn hs h hη.le
  obtain ⟨g,hg,_,hm,_⟩ := (BL.endpoints hn hs one_pos).2
  have hz : V.errorV s g=0 := sub_eq_zero.mpr ((hg.var_sharp hn hs).2.mpr hm).symm
  refine ⟨(admissible hn hs h hp.le).2.1,csSup_le ⟨_,g,hg,hz.le.trans hp.le,rfl⟩ ?_⟩
  rintro _ ⟨f,hf,hv,rfl⟩
  have hv' : 0 ≤ V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
  rcases hv'.eq_or_lt with h0|h0
  · exact (FP.bounds hf hn hs).2.trans (((V.zero_dist hf hn hs).mpr h0.symm).le.trans
      (add_nonneg hd.1 (mul_nonneg hC.le hp.le)))
  obtain ⟨hb',he₁⟩ := he f hf ⟨h0,hv.trans_lt he'⟩
  have hlim : V.errorV s (recon s u v f) ≤ (1+δ)*ε :=
    (le_add_of_nonneg_left (slack_nn s u v f)).trans (he₁.trans
      (mul_le_mul_of_nonneg_left hv (by positivity)))
  have hi : FP.dist s (recon s u v f) ≤ two n s u v ((1+δ)*ε) :=
    hd.2.2 _ _ (actual hf h.lo h.hi) hlim
  linarith only [hi,(abs_le.mp hb'.2.2.2).2,mul_le_mul_of_nonneg_left hv hC.le]
end Planar.NC
