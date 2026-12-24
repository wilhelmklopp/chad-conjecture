import Shepp.Signs.Basic
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Random signs: bounds for the counts

* `cntZero_odd`: `cntZero (2 h) = 0` for odd `h`.
* `cntZero_mul_le`: `h * cntZero (2 h) ≤ C(2h, h)`, by exchanging one plus sign with one minus sign.
* `cntOne_le`: a bound for `cntOne (2 p + 1)`. The places are `-p, …, p`; the places `d` and `-d` with
  opposite signs form a set `A`, and for the big `d ∈ A` the sets of plus signs form an antichain (Sperner).
-/

open Finset

namespace Shepp.Signs

/-! ### Sign vectors and their sets of plus signs -/

lemma sum_mul_sz {ι : Type*} (s : Finset ι) (v : ι → ℤ) (e : ι → Bool) :
    ∑ j ∈ s, v j * sz (e j) = 2 * ∑ j ∈ s.filter (fun j => e j = true), v j - ∑ j ∈ s, v j := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : e j <;> simp [sz]
  ring

lemma sum_sz {ι : Type*} (s : Finset ι) (e : ι → Bool) :
    ∑ j ∈ s, sz (e j) = 2 * (#(s.filter fun j => e j = true) : ℤ) - #s := by
  have := sum_mul_sz s (fun _ => 1) e
  simpa using this

/-! ### Even length -/

/-- The weight of the place `j`. -/
def vt (h : ℕ) (j : Fin (2 * h)) : ℤ := 2 * ((j : ℕ) : ℤ) + 1 - ((2 * h : ℕ) : ℤ)

lemma sum_vt (h : ℕ) : ∑ j, vt h j = 0 := by
  have h1 : ∀ n : ℕ, ∑ j ∈ range n, (2 * (j : ℤ) + 1) = (n : ℤ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∑ j, vt h j = ∑ j ∈ range (2 * h), (2 * (j : ℤ) + 1 - ((2 * h : ℕ) : ℤ)) :=
    (Finset.sum_range (fun j : ℕ => 2 * (j : ℤ) + 1 - ((2 * h : ℕ) : ℤ))).symm
  rw [h2, Finset.sum_sub_distrib, h1]
  simp
  ring

/-- The sets of plus signs that are counted by `cntZero (2 h)`. -/
def zset (h : ℕ) : Finset (Finset (Fin (2 * h))) :=
  (powersetCard h univ).filter fun S => ∑ j ∈ S, vt h j = 0

lemma cntZero_le_zset (h : ℕ) : cntZero (2 * h) ≤ #(zset h) := by
  unfold cntZero
  refine Finset.card_le_card_of_injOn (fun e => univ.filter fun j => e j = true) ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨h1, h2⟩ := he
    unfold tot at h1
    rw [sum_sz] at h1
    have h3 := sum_mul_sz univ (vt h) e
    have h4 : ∑ j, vt h j * sz (e j) = 0 := h2
    rw [h4, sum_vt] at h3
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    simp only [zset, Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · push_cast at h1
      omega
    · linarith
  · intro e _ e' _ hee
    funext j
    have := Finset.ext_iff.1 hee j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this

theorem cntZero_odd {h : ℕ} (hh : Odd h) : cntZero (2 * h) = 0 := by
  refine Nat.le_zero.1 ((cntZero_le_zset h).trans (le_of_eq ?_))
  rw [Finset.card_eq_zero, zset, Finset.filter_eq_empty_iff]
  intro S hS h0
  have hc : #S = h := (Finset.mem_powersetCard.1 hS).2
  have h1 : ∑ j ∈ S, vt h j = 2 * ∑ j ∈ S, (((j : ℕ) : ℤ) - h) + #S := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold vt
    push_cast
    ring
  rw [h0, hc] at h1
  obtain ⟨k, hk⟩ := hh
  omega

theorem cntZero_mul_le (h : ℕ) : h * cntZero (2 * h) ≤ (2 * h).choose h := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  have key : #((zset h).sigma fun S => S ×ˢ Sᶜ) ≤
      #((powersetCard h (univ : Finset (Fin (2 * h)))).sigma fun S => S) := by
    refine Finset.card_le_card_of_injOn (fun q => ⟨insert q.2.2 (q.1.erase q.2.1), q.2.2⟩) ?_ ?_
    · rintro ⟨S, x, y⟩ hq
      simp only [zset, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_product, Finset.mem_compl] at hq ⊢
      obtain ⟨⟨hc, -⟩, hx, hy⟩ := hq
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem (fun hh => hy (Finset.mem_of_mem_erase hh)),
        Finset.card_erase_of_mem hx]
      omega
    · rintro ⟨S, x, y⟩ hq ⟨S', x', y'⟩ hq' heq
      simp only [zset, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_product, Finset.mem_compl] at hq hq'
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hS, rfl⟩ := heq
      obtain ⟨⟨-, h0⟩, hx, hy⟩ := hq
      obtain ⟨⟨-, h0'⟩, hx', hy'⟩ := hq'
      have hn : y ∉ S.erase x := fun hh => hy (Finset.mem_of_mem_erase hh)
      have hn' : y ∉ S'.erase x' := fun hh => hy' (Finset.mem_of_mem_erase hh)
      have hE : S.erase x = S'.erase x' := by
        rw [← Finset.erase_insert hn, hS, Finset.erase_insert hn']
      have h1 := Finset.add_sum_erase S (vt h) hx
      have h2 := Finset.add_sum_erase S' (vt h) hx'
      rw [hE] at h1
      have h3 : vt h x = vt h x' := by linarith
      have h4 : x = x' := by
        unfold vt at h3
        apply Fin.ext
        omega
      subst h4
      have h5 : S = S' := by rw [← Finset.insert_erase hx, hE, Finset.insert_erase hx']
      subst h5
      rfl
  rw [Finset.card_sigma, Finset.card_sigma] at key
  have h1 : ∑ S ∈ zset h, #(S ×ˢ Sᶜ) = #(zset h) * (h * h) := by
    rw [Finset.sum_const_nat]
    intro S hS
    have hc : #S = h := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, hc]
    congr 1
    omega
  have h2 : ∑ S ∈ powersetCard h (univ : Finset (Fin (2 * h))), #S = (2 * h).choose h * h := by
    rw [Finset.sum_const_nat (m := h) fun S hS => (Finset.mem_powersetCard.1 hS).2,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2] at key
  have h3 : #(zset h) * h ≤ (2 * h).choose h := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    linarith
  calc h * cntZero (2 * h) ≤ h * #(zset h) := Nat.mul_le_mul_left _ (cntZero_le_zset h)
    _ = #(zset h) * h := mul_comm _ _
    _ ≤ _ := h3

/-! ### Sperner inside a finite set -/

lemma sperner_rel {α : Type*} [DecidableEq α] (B : Finset α) (F : Finset (Finset α))
    (hB : ∀ Q ∈ F, Q ⊆ B) (hA : ∀ Q ∈ F, ∀ Q' ∈ F, Q ⊆ Q' → Q = Q') : #F ≤ (#B).choose (#B / 2) := by
  have hback : ∀ Q ∈ F, (Q.subtype (· ∈ B)).map (Function.Embedding.subtype _) = Q := fun Q hQ =>
    Finset.subtype_map_of_mem fun x hx => hB Q hQ hx
  have hinj : Set.InjOn (fun Q : Finset α => Q.subtype (· ∈ B)) (F : Set (Finset α)) := by
    intro Q hQ Q' hQ' h
    rw [← hback Q hQ, ← hback Q' hQ']
    exact congrArg _ h
  rw [← Finset.card_image_of_injOn hinj]
  have hanti : IsAntichain (· ⊆ ·)
      (SetLike.coe (F.image fun Q : Finset α => Q.subtype (· ∈ B))) := by
    intro X hX Y hY hne hsub
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY)
    apply hne
    have : Q = Q' := by
      apply hA Q hQ Q' hQ'
      rw [← hback Q hQ, ← hback Q' hQ']
      exact Finset.map_subset_map.2 hsub
    rw [this]
  have := hanti.sperner
  rwa [Fintype.card_coe] at this

/-! ### Odd length -/

/-- The middle place. -/
def mid (p : ℕ) : Fin (2 * p + 1) := ⟨p, by omega⟩

/-- The place `i + 1` to the right of the middle. -/
def hi {p : ℕ} (i : Fin p) : Fin (2 * p + 1) := ⟨p + (i + 1), by omega⟩

/-- The place `i + 1` to the left of the middle. -/
def lo {p : ℕ} (i : Fin p) : Fin (2 * p + 1) := ⟨p - 1 - i, by omega⟩

lemma sum_split {p : ℕ} (f : Fin (2 * p + 1) → ℤ) :
    ∑ j, f j = f (mid p) + ∑ i : Fin p, (f (hi i) + f (lo i)) := by
  set g : ℕ → ℤ := fun j => if h : j < 2 * p + 1 then f ⟨j, h⟩ else 0 with hg
  have h1 : ∑ j, f j = ∑ j ∈ range (2 * p + 1), g j := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, dite_eq_left j.2]
  have h2 : ∀ i : Fin p, f (hi i) = g (p + ((i : ℕ) + 1)) := by
    intro i
    have : p + ((i : ℕ) + 1) < 2 * p + 1 := by omega
    simp only [hg, dite_eq_left this]
    rfl
  have h3 : ∀ i : Fin p, f (lo i) = g (p - 1 - (i : ℕ)) := by
    intro i
    have : p - 1 - (i : ℕ) < 2 * p + 1 := by omega
    simp only [hg, dite_eq_left this]
    rfl
  have h4 : f (mid p) = g (p + 0) := by
    have : p + 0 < 2 * p + 1 := by omega
    simp only [hg, dite_eq_left this]
    rfl
  rw [h1, show 2 * p + 1 = p + (p + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    Finset.sum_add_distrib, h4]
  simp only [h2, h3]
  rw [← Finset.sum_range (fun i => g (p + (i + 1))), ← Finset.sum_range (fun i => g (p - 1 - i)),
    Finset.sum_range_reflect]
  ring

/-- The distances from the middle at which the two signs differ. -/
def opp {p : ℕ} (e : Fin (2 * p + 1) → Bool) : Finset (Fin p) := univ.filter fun i => e (hi i) ≠ e (lo i)

/-- The big distances: `2 d ≥ p + 2` for `d = i + 1`. -/
def big (p : ℕ) : Finset (Fin p) := univ.filter fun i => p ≤ 2 * (i : ℕ)

lemma card_big (p : ℕ) : #(big p) = p / 2 := by
  have : (big p).map Fin.valEmbedding = Finset.Ico ((p + 1) / 2) p := by
    ext x
    simp only [big, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, by simp only; omega, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
  omega

lemma tot_eq {p : ℕ} (e : Fin (2 * p + 1) → Bool) :
    tot e = sz (e (mid p)) + 2 * ∑ i ∈ (opp e)ᶜ, sz (e (hi i)) := by
  unfold tot
  rw [sum_split fun j => sz (e j), opp, Finset.compl_filter, Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases e (hi i) <;> cases e (lo i) <;> simp [sz]

lemma mom_eq {p : ℕ} (e : Fin (2 * p + 1) → Bool) :
    mom e = 4 * ∑ i ∈ opp e, (((i : ℕ) : ℤ) + 1) * sz (e (hi i)) := by
  unfold mom
  rw [sum_split fun j : Fin (2 * p + 1) => (2 * ((j : ℕ) : ℤ) + 1 - ((2 * p + 1 : ℕ) : ℤ)) * sz (e j),
    opp, Finset.sum_filter, Finset.mul_sum]
  have h0 : (2 * (((mid p : Fin (2 * p + 1)) : ℕ) : ℤ) + 1 - ((2 * p + 1 : ℕ) : ℤ)) = 0 := by
    simp only [mid]; push_cast; ring
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (2 * (((hi i : Fin (2 * p + 1)) : ℕ) : ℤ) + 1 - ((2 * p + 1 : ℕ) : ℤ)) =
      2 * (((i : ℕ) : ℤ) + 1) := by
    simp only [hi]; push_cast; ring
  have h2 : (2 * (((lo i : Fin (2 * p + 1)) : ℕ) : ℤ) + 1 - ((2 * p + 1 : ℕ) : ℤ)) =
      -(2 * (((i : ℕ) : ℤ) + 1)) := by
    have := i.2
    simp only [lo]
    omega
  rw [h1, h2]
  cases e (hi i) <;> cases e (lo i) <;> simp [sz] <;> ring

/-- The sets of plus signs among the big opposite places, when the other opposite places have the plus signs
`R`. -/
def fam {p : ℕ} (A R : Finset (Fin p)) : Finset (Finset (Fin p)) :=
  (A ∩ big p).powerset.filter fun Q =>
    |4 * (∑ i ∈ R, (((i : ℕ) : ℤ) + 1) + ∑ i ∈ Q, (((i : ℕ) : ℤ) + 1)) -
      2 * ∑ i ∈ A, (((i : ℕ) : ℤ) + 1)| ≤ p + 1

lemma card_fam {p : ℕ} (A R : Finset (Fin p)) :
    #(fam A R) ≤ (#(A ∩ big p)).choose (#(A ∩ big p) / 2) := by
  refine sperner_rel _ _ (fun Q hQ => Finset.mem_powerset.1 (Finset.mem_filter.1 hQ).1) ?_
  intro Q hQ Q' hQ' hsub
  by_contra hne
  obtain ⟨x, hx', hx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hQ
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hQ'
  have hbig : p ≤ 2 * (x : ℕ) :=
    (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_powerset.1 h1' hx')).2).2
  have h3 : ∑ i ∈ insert x Q, (((i : ℕ) : ℤ) + 1) ≤ ∑ i ∈ Q', (((i : ℕ) : ℤ) + 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
    exact Finset.insert_subset hx' hsub
  rw [Finset.sum_insert hx] at h3
  rw [abs_le] at h2 h2'
  have : (p : ℤ) ≤ 2 * ((x : ℕ) : ℤ) := by exact_mod_cast hbig
  linarith [h2.1, h2'.2]

/-- The target of the encoding of the sign vectors counted by `cntOne (2 p + 1)`. -/
def code (p : ℕ) : Finset (Σ _ : Finset (Fin p), Finset (Fin p) × (Σ _ : Finset (Fin p), Finset (Fin p))) :=
  (univ : Finset (Finset (Fin p))).sigma fun A =>
    (powersetCard ((#Aᶜ + 1) / 2) Aᶜ) ×ˢ ((A \ big p).powerset.sigma fun R => fam A R)

lemma cntOne_le_code (p : ℕ) : cntOne (2 * p + 1) ≤ #(code p) := by
  unfold cntOne
  refine Finset.card_le_card_of_injOn (fun e => ⟨opp e, ((opp e)ᶜ.filter fun i => e (hi i) = true),
    ⟨(opp e \ big p).filter fun i => e (hi i) = true, (opp e ∩ big p).filter fun i => e (hi i) = true⟩⟩) ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨h1, h2⟩ := he
    simp only [code, fam, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_powersetCard, Finset.filter_subset, Finset.mem_sigma,
      Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rw [tot_eq, sum_sz] at h1
      have h3 : sz (e (mid p)) = 1 ∨ sz (e (mid p)) = -1 := by cases e (mid p) <;> simp [sz]
      omega
    · rw [mom_eq, sum_mul_sz] at h2
      have h3 : ∑ i ∈ (opp e).filter (fun i => e (hi i) = true), (((i : ℕ) : ℤ) + 1) =
          ∑ i ∈ (opp e \ big p).filter (fun i => e (hi i) = true), (((i : ℕ) : ℤ) + 1) +
          ∑ i ∈ (opp e ∩ big p).filter (fun i => e (hi i) = true), (((i : ℕ) : ℤ) + 1) := by
        rw [← Finset.sum_union, ← Finset.filter_union, Finset.sdiff_union_inter]
        exact Finset.disjoint_filter_filter (Finset.disjoint_sdiff_inter _ _)
      rw [h3] at h2
      rw [abs_le] at h2 ⊢
      push_cast at h2
      constructor <;> linarith [h2.1, h2.2]
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨hA, hP, hR, hQ⟩ := heq
    have hhi : ∀ i, e (hi i) = e' (hi i) := by
      intro i
      have a1 := Finset.ext_iff.1 hP i
      have a2 := Finset.ext_iff.1 hR i
      have a3 := Finset.ext_iff.1 hQ i
      rw [← hA] at a1 a2 a3
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_inter] at a1 a2 a3
      rw [Bool.eq_iff_iff]
      by_cases c1 : i ∈ opp e <;> by_cases c2 : i ∈ big p <;> simp only [c1, c2] at a1 a2 a3 <;> tauto
    have hlo : ∀ i, e (lo i) = e' (lo i) := by
      intro i
      have a1 := Finset.ext_iff.1 hA i
      simp only [opp, Finset.mem_filter, Finset.mem_univ, true_and, ← hhi i] at a1
      revert a1
      cases e (hi i) <;> cases e (lo i) <;> cases e' (lo i) <;> simp
    have hmid : e (mid p) = e' (mid p) := by
      have b1 := he.1
      have b2 := he'.1
      rw [tot_eq] at b1 b2
      rw [← hA] at b2
      simp only [← hhi] at b2
      have b3 : sz (e (mid p)) = sz (e' (mid p)) := by linarith
      revert b3
      cases e (mid p) <;> cases e' (mid p) <;> simp [sz]
    funext j
    rcases lt_trichotomy (j : ℕ) p with hj | hj | hj
    · have : j = lo ⟨p - 1 - j, by omega⟩ := by
        apply Fin.ext; simp only [lo]; omega
      rw [this]; exact hlo _
    · have : j = mid p := Fin.ext hj
      rw [this]; exact hmid
    · have : j = hi ⟨j - p - 1, by omega⟩ := by
        apply Fin.ext; simp only [hi]; omega
      rw [this]; exact hhi _

theorem cntOne_le (p : ℕ) : cntOne (2 * p + 1) ≤ ∑ A : Finset (Fin p),
    (#Aᶜ).choose (#Aᶜ / 2) * (2 ^ #(A \ big p) * (#(A ∩ big p)).choose (#(A ∩ big p) / 2)) := by
  refine (cntOne_le_code p).trans ?_
  rw [code, Finset.card_sigma]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_sigma,
    Nat.choose_symm_of_eq_add (show #Aᶜ = (#Aᶜ + 1) / 2 + #Aᶜ / 2 by omega)]
  refine Nat.mul_le_mul_left _ ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun R _ => card_fam A R).trans ?_
  rw [Finset.card_powerset, smul_eq_mul]

end Shepp.Signs
