import BAPContact
import XTFatou
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {s c b y : ℝ} {A K U V W : Set (Space n)}

variable {d : ℕ → ℝ} {L : ℕ → Set (Space n)}
  {X : ℕ → ℝ → Set (Space n)} {k B : ℕ → ℝ → ℝ} {R P : ℝ}

def probe (A K U : Set (Space n)) (d r : ℝ) :=
  (volume.real ((r • A)∩U)-volume.real ((r • A)∩K))/d

def tested (A U W : Set (Space n)) (c : ℝ) :=
  HG.delta (A∩U) (A∩W)+c*(volume.real (A∩U)-volume.real (A∩W))

theorem local_lower (ha : IsCompact A) (hu : IsCompact U) (hw : IsCompact W)
    (hv : Convex ℝ A) (h₀ : 0∈A) (hW : Convex ℝ W) (hz : 0∈W)
    (hk : Flat A K) (hb : 0<b) (hy : 0<y) (s c : ℝ) {e : ℝ} (he : 0<e) :
    w n s y*((1+c)*probe A K U e 1-2*probe A K U e (clip s b y)) +
      charge n s c b y*probe A K W e 1 ≤ w n s y*tested A U W c/e := by
  have hh := wall_lower ha hu hw hv h₀ hW hz hk hb hy s c
  unfold probe tested
  rw [one_smul]
  apply le_trans _ (div_le_div_of_nonneg_right hh he.le)
  unfold wall
  exact le_of_eq (by ring)

/-- Fixed-height minorant. k allows the change of scale from the
comparison peak and can depend on y. Only its pointwise limit matters. -/
theorem tested_limit (hn : 1<n) (ha : IsCompact A) (hv : Convex ℝ A) (h₀ : 0∈A)
    (hk : Flat A K) (hd : ∀ j, 0<d j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hp : Tendsto (fun j => probe A K (L j) (d j) 1) atTop (𝓝 P))
    (hb : 0<b) (hy : 0<y) (c : ℝ)
    (hu : ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun j => probe A K (X j y) (d j) t)
      atTop (𝓝 (R*(T s y)⁻¹*t^(n-1))))
    (ht : Tendsto (fun j => k j y) atTop (𝓝 1))
    (hdm : ∀ᶠ j in atTop, k j y*(w n s y*tested A (X j y) (L j) c/d j) ≤ B j y) :
    ∀ l : ℝ, l < charge n s c b y*P-charge (n-1) s c b y*R →
      ∀ᶠ j in atTop, l≤B j y := by
  have h₁ := (hx 1 ⟨zero_lt_one,le_rfl⟩).const_mul (1+c)
  have h₂ := (hx _ (clip_mem (s:=s) hb hy)).const_mul 2
  have h₃ := ht.mul (((h₁.sub h₂).const_mul (w n s y)).add (hp.const_mul (charge n s c b y)))
  have he : 1*(w n s y*((1+c)*(R*(T s y)⁻¹*(1:ℝ)^(n-1))-
      2*(R*(T s y)⁻¹*clip s b y^(n-1)))+charge n s c b y*P) =
      charge n s c b y*P-charge (n-1) s c b y*R := by
    unfold charge
    rw [one_pow,←w_inv (by omega : 0<n) s hy]
    ring
  rw [he] at h₃
  intro l hl
  filter_upwards [hw,hu,ht.eventually_const_lt zero_lt_one,hdm,h₃.eventually_const_lt hl]
    with j hj hj' hpos hB ht'
  exact (ht'.le.trans (mul_le_mul_of_nonneg_left (local_lower ha hj' hj.1 hv h₀
    hj.2.1 hj.2.2 hk hb hy s c (hd j)) hpos.le)).trans hB

/-- All positive heights. No angular expansion of the comparison body is
assumed. Its sole scalar projection P cancels identically. For the contact
premium use R<0 and the quantile parameter opposite to the fit parameter. -/
theorem contact_lower (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : IsCompact A) (hv : Convex ℝ A) (h₀ : 0∈A)
    (hk : Flat A K) (hd : ∀ j, 0<d j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hp : Tendsto (fun j => probe A K (L j) (d j) 1) atTop (𝓝 P))
    (hu : ∀ y>0, ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ y>0, ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun j => probe A K (X j y) (d j) t)
      atTop (𝓝 (R*(T s y)⁻¹*t^(n-1))))
    (ht : ∀ y>0, Tendsto (fun j => k j y) atTop (𝓝 1))
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hB : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hdm : ∀ y>0, ∀ᶠ j in atTop, k j y*(w n s y*tested A (X j y) (L j) c/d j) ≤ B j y) :
    ∀ l : ℝ, l < (-R)*priceStar n s c*FG.J n s 0 →
      ∀ᶠ j in atTop, l≤∫ y in Ioi 0, B j y := by
  have hb := bStar_pos hn hs hc
  have h₁ := (charge_int hs c hb).mul_const P
  have h₂ := (charge_int (smaller hs (Nat.sub_le n 1)) c hb).mul_const R
  let G := fun y => charge n s c (bStar n s c) y * P-charge (n-1) s c (bStar n s c) y * R
  have hg : IntegrableOn G (Ioi 0) := h₁.sub h₂
  have he : (∫ y in Ioi 0, G y) = (-R)*priceStar n s c*FG.J n s 0 := by
    unfold G
    rw [integral_sub h₁ h₂,integral_mul_const,integral_mul_const,charge_zero hn hs hc,
      charge_price hn hs hc]
    ring
  rw [←he]
  exact XT.fatou hi (hB.mono fun _ hj => (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
    hj y hy) hg ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      tested_limit hn ha hv h₀ hk hd hw hp hb hy c (hu y hy) (hx y hy) (ht y hy) (hdm y hy))

end Planar.BAP
