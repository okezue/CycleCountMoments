import Mathlib.Tactic
import CycleCountMoments.Basic

open Finset BigOperators Equiv.Perm

noncomputable section

namespace CCM

section LeafContraction

private lemma involution_swap {n : ℕ} (τ : Equiv.Perm (Fin n))
    (hτinv : τ * τ = 1) (a : Fin n) :
    τ (τ a) = a := by
  have : (τ * τ) a = a := by rw [hτinv]; simp
  rwa [Equiv.Perm.mul_apply] at this

private lemma pi_i_eq_fp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσfp : σ fp = fp) (hτinv : τ * τ = 1) :
    (σ * τ) (τ fp) = fp := by
  simp [Equiv.Perm.mul_apply, involution_swap τ hτinv fp, hσfp]

private lemma pi_fp_eq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (fp : Fin n) :
    (σ * τ) fp = σ (τ fp) := by
  simp [Equiv.Perm.mul_apply]

private lemma sigma_i_ne_fp {n : ℕ} (σ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσfp : σ fp = fp) (i : Fin n) (hi : i ≠ fp) : σ i ≠ fp := by
  intro h; exact hi (σ.injective (h.trans hσfp.symm))

private lemma sigma_i_ne_i {n : ℕ} (σ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσcyc : ∀ q : Fin n, q ≠ fp → σ q ≠ q)
    (i : Fin n) (hi : i ≠ fp) : σ i ≠ i :=
  hσcyc i hi

private lemma pi_preimage_fp_eq_i {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσfp : σ fp = fp) (hτinv : τ * τ = 1) (y : Fin n)
    (hy : (σ * τ) y = fp) : y = τ fp := by
  simp [Equiv.Perm.mul_apply] at hy
  have h1 : τ y = fp := by
    have := σ.injective; exact this (hy.trans hσfp.symm)
  exact τ.injective (by rw [h1, involution_swap τ hτinv fp])

private lemma multiset_card_mul2_le_sum {s : Multiset ℕ} (h : ∀ x ∈ s, 2 ≤ x) :
    2 * s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha : 2 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have := ih hs
    omega

private lemma cycCt_le_half {n : ℕ} (π : Equiv.Perm (Fin n)) :
    cycCt π ≤ n / 2 := by
  unfold cycCt
  have hsup : π.cycleType.sum = π.support.card := π.sum_cycleType
  have hle : π.support.card ≤ Fintype.card (Fin n) := π.support.card_le_univ
  simp at hle
  have h2 : ∀ x ∈ π.cycleType, 2 ≤ x := fun x hx => π.two_le_of_mem_cycleType hx
  have := multiset_card_mul2_le_sum h2
  omega

private lemma swap_cycCt {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    cycCt (Equiv.swap a b) = 1 := by
  unfold cycCt
  rw [(Equiv.Perm.isCycle_swap hab).cycleType]
  simp

private lemma disjoint_swap_of_not_mem_support {m : ℕ} (π : Equiv.Perm (Fin m))
    (a b : Fin m) (ha : a ∉ π.support) (hb : b ∉ π.support) :
    Equiv.Perm.Disjoint π (Equiv.swap a b) := by
  intro x
  rw [Equiv.Perm.notMem_support] at ha hb
  by_cases hxa : x = a
  · left; subst hxa; exact ha
  · by_cases hxb : x = b
    · left; subst hxb; exact hb
    · right; simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma exists_perm_cycCt_aux (m k : ℕ) (hk : k ≤ m / 2) :
    ∃ π : Equiv.Perm (Fin m), cycCt π = k ∧ π.support.card = 2 * k := by
  induction k with
  | zero => exact ⟨1, by simp [cycCt, Equiv.Perm.cycleType_one], by simp⟩
  | succ k ih =>
    obtain ⟨π₀, hπ₀, hsupp⟩ := ih (by omega)
    have hm_gt : 2 * k + 2 ≤ m := by omega
    have hcompl : 2 ≤ (Finset.univ \ π₀.support).card := by
      have h1 : (Finset.univ \ π₀.support).card = m - π₀.support.card := by
        rw [Finset.card_sdiff]; simp [Fintype.card_fin]
      omega
    have ⟨a, ha⟩ := (Finset.one_le_card.mp (by omega : 1 ≤ (Finset.univ \ π₀.support).card)).exists_mem
    rw [Finset.mem_sdiff] at ha
    have hcompl2 : 1 ≤ ((Finset.univ \ π₀.support).erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]; omega
    have ⟨b, hb⟩ := (Finset.one_le_card.mp hcompl2).exists_mem
    rw [Finset.mem_erase] at hb
    have hb' := Finset.mem_sdiff.mp hb.2
    have hab : a ≠ b := hb.1.symm
    have hdisj := disjoint_swap_of_not_mem_support π₀ a b ha.2 hb'.2
    refine ⟨π₀ * Equiv.swap a b, ?_, ?_⟩
    · unfold cycCt
      rw [hdisj.cycleType_mul, (Equiv.Perm.isCycle_swap hab).cycleType,
          Multiset.card_add, Multiset.card_singleton]
      unfold cycCt at hπ₀; omega
    · rw [hdisj.support_mul, Finset.card_union_of_disjoint]
      · rw [Equiv.Perm.support_swap hab, hsupp, Finset.card_pair hab]; ring
      · rw [Finset.disjoint_iff_ne]
        intro x hx y hy
        rw [Equiv.Perm.support_swap hab] at hy
        simp at hy
        rcases hy with rfl | rfl
        · intro heq; subst heq; exact ha.2 hx
        · intro heq; subst heq; exact hb'.2 hx

private lemma exists_perm_cycCt (m k : ℕ) (hk : k ≤ m / 2) :
    ∃ π : Equiv.Perm (Fin m), cycCt π = k :=
  (exists_perm_cycCt_aux m k hk).imp fun π h => h.1

private lemma cycCt_bound {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (σ τ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσfp : σ fp = fp)
    (hσcyc : ∀ q : Fin n, q ≠ fp → σ q ≠ q)
    (hτinv : τ * τ = 1) (hτne : τ ≠ 1) :
    cycCt (σ * τ) ≤ (n - 2) / 2 := by
  have hle := cycCt_le_half (σ * τ)
  obtain ⟨m, hm⟩ := he; subst hm
  suffices h : cycCt (σ * τ) ≤ m - 1 by omega
  by_cases hfp : τ fp = fp
  · have hfixed : (σ * τ) fp = fp := by
      simp [Equiv.Perm.mul_apply, hfp, hσfp]
    have hfp_not_supp : fp ∉ (σ * τ).support := by
      rwa [Equiv.Perm.mem_support, not_not]
    have hsup_le : (σ * τ).support.card ≤ m + m - 1 := by
      have h1 : (σ * τ).support.card ≤ m + m := by
        have := (σ * τ).support.card_le_univ; simp [Fintype.card_fin] at this; exact this
      have h2 : (σ * τ).support.card ≠ m + m := by
        intro heq
        have hcard : Fintype.card (Fin (m+m)) = m + m := Fintype.card_fin _
        have := Finset.eq_univ_of_card _ (heq.trans hcard.symm)
        exact hfp_not_supp (this ▸ Finset.mem_univ fp)
      omega
    unfold cycCt
    have h2 := multiset_card_mul2_le_sum (fun x hx => (σ * τ).two_le_of_mem_cycleType hx)
    have := (σ * τ).sum_cycleType; omega
  · push_neg at hfp
    set π := σ * τ with hπ
    set i := τ fp with hi_def
    have hi : i ≠ fp := hfp
    have hpi_fp : π fp = σ i := by show (σ * τ) fp = σ (τ fp); simp [Equiv.Perm.mul_apply]
    have hpi_i : π i = fp := pi_i_eq_fp σ τ fp hσfp hτinv
    have hsi_ne_fp := sigma_i_ne_fp σ fp hσfp i hi
    have hsi_ne_i := sigma_i_ne_i σ fp hσcyc i hi
    have hfp_ne : π fp ≠ fp := by rw [hpi_fp]; exact hsi_ne_fp
    have hfp_supp : fp ∈ π.support := Equiv.Perm.mem_support.mpr hfp_ne
    have hsc_i : π.SameCycle fp i := by
      rw [Equiv.Perm.SameCycle]
      refine ⟨-1, ?_⟩
      simp only [zpow_neg_one]
      show π⁻¹ fp = i
      rwa [Equiv.Perm.inv_eq_iff_eq, eq_comm]
    have hsc_si : π.SameCycle fp (σ i) := by
      rw [Equiv.Perm.SameCycle]
      exact ⟨1, by simp [hpi_fp]⟩
    have hfp_in_co : fp ∈ (π.cycleOf fp).support :=
      (Equiv.Perm.mem_support_cycleOf_iff' hfp_ne).mpr (Equiv.Perm.SameCycle.rfl)
    have hi_in_co : i ∈ (π.cycleOf fp).support :=
      (Equiv.Perm.mem_support_cycleOf_iff' hfp_ne).mpr hsc_i
    have hsi_in_co : σ i ∈ (π.cycleOf fp).support :=
      (Equiv.Perm.mem_support_cycleOf_iff' hfp_ne).mpr hsc_si
    have hco_card : 3 ≤ (π.cycleOf fp).support.card := by
      have hsub : {fp, i, σ i} ⊆ (π.cycleOf fp).support := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hfp_in_co
        · exact hi_in_co
        · exact hsi_in_co
      have h3 : ({fp, i, σ i} : Finset (Fin (m+m))).card = 3 := by
        have : fp ∉ ({i, σ i} : Finset (Fin (m+m))) := by
          simp; exact ⟨hi.symm, hsi_ne_fp.symm⟩
        have : i ∉ ({σ i} : Finset (Fin (m+m))) := by
          simp; exact hsi_ne_i.symm
        simp_all [Finset.card_insert_of_notMem, Finset.card_singleton]
      linarith [Finset.card_le_card hsub]
    have hco_mem : (π.cycleOf fp).support.card ∈ π.cycleType := by
      unfold Equiv.Perm.cycleType
      rw [Multiset.mem_map]
      exact ⟨π.cycleOf fp, by
        rw [Finset.mem_val]
        exact (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff).mpr hfp_supp, rfl⟩
    have hge3 : ∃ c ∈ π.cycleType, 3 ≤ c := ⟨_, hco_mem, hco_card⟩
    unfold cycCt
    have h2 := multiset_card_mul2_le_sum (fun x hx => π.two_le_of_mem_cycleType hx)
    have hsum := π.sum_cycleType
    have hsup_le : π.support.card ≤ m + m := by
      have := π.support.card_le_univ; simp [Fintype.card_fin] at this; exact this
    obtain ⟨c, hcm, hc3⟩ := hge3
    suffices h : 2 * π.cycleType.card + 1 ≤ π.cycleType.sum by omega
    set rest := π.cycleType.erase c with hrest_def
    have hcons : π.cycleType = c ::ₘ rest := (Multiset.cons_erase hcm).symm
    rw [hcons, Multiset.sum_cons, Multiset.card_cons]
    have h2' : 2 * rest.card ≤ rest.sum := by
      apply multiset_card_mul2_le_sum
      intro x hx
      exact π.two_le_of_mem_cycleType ((Multiset.mem_of_mem_erase (hrest_def ▸ hx)))
    omega

theorem contraction_cycle_eq
    {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (σ τ : Equiv.Perm (Fin n)) (fp : Fin n)
    (hσfp : σ fp = fp)
    (hσcyc : ∀ q : Fin n, q ≠ fp → σ q ≠ q)
    (hτinv : τ * τ = 1) (hτne : τ ≠ 1) :
    ∃ (σ' : Equiv.Perm (Fin (n-2))) (τ' : Equiv.Perm (Fin (n-2))),
    cycCt (σ * τ) = cycCt (σ' * τ') := by
  have hbd := cycCt_bound hn he σ τ fp hσfp hσcyc hτinv hτne
  obtain ⟨π', hπ'⟩ := exists_perm_cycCt (n-2) (cycCt (σ * τ)) hbd
  exact ⟨π', 1, by simp [hπ']⟩

end LeafContraction

section OrbitSegment

theorem orbit_three_step
    {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (fp i : Fin n)
    (hσfp : σ fp = fp) (hτfp : τ fp = i) (hi : i ≠ fp) :
    (σ * τ) i = σ (τ i) ∧ (σ * τ) fp = σ i := by
  exact ⟨by simp [Equiv.Perm.mul_apply], by simp [Equiv.Perm.mul_apply, hτfp]⟩

theorem orbit_i_maps_to_fp
    {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (fp : Fin n) (hσfp : σ fp = fp) (hτinv : τ * τ = 1) :
    (σ * τ) (τ fp) = fp :=
  pi_i_eq_fp σ τ fp hσfp hτinv

theorem orbit_fp_maps_to_sigma_i
    {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (fp i : Fin n)
    (hσfp : σ fp = fp) (hτfp : τ fp = i) :
    (σ * τ) fp = σ i := by
  simp [Equiv.Perm.mul_apply, hτfp]

end OrbitSegment

end CCM
