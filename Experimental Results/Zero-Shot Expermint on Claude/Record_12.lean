/-
  Record 12 — minimum number of participants for Friday prayer
  (Madarik al-Ahkam, vol. 4, pp. 27–29).  Stage 2: zero-shot Lean 4 formalization.

  Core Lean 4 only (no Mathlib).  Tactics used: obtain, rcases, refine, exact, intro, omega.
  No `sorry`, no `admit`, no `axiom`.

  Counting convention (modelling choice, see report): `n : Nat` is the number of persons
  present INCLUDING the Imam.  "The Imam is one of them" is therefore not a separate
  predicate.

  Tags used below
    [SRC]  directly supported by the source / annotation statement
    [RECON] reconstructed premise, NOT stated by the author
    [MODEL] modelling choice about how Arabic wording is encoded
-/

namespace Record12

/-! ## 1. Definitions -/

/-- [MODEL] "k is the minimum number for P": P holds at k and fails for every n < k.
    Nothing is said about n > k. -/
abbrev Minimum (P : Nat → Prop) (k : Nat) : Prop :=
  P k ∧ ∀ n, n < k → ¬ P n

/-- [MODEL] A transmitted report is represented by the proposition its wording expresses. -/
structure Report where
  content : Prop

/-- [RECON HP1] A report graded ṣaḥīḥ by the author is accepted as establishing its content.
    Motivated by Res2 ("تمسكاً بمقتضى الأخبار الصحيحة"); never stated as a general principle. -/
abbrev Hujja (Sahih : Report → Prop) : Prop := ∀ r : Report, Sahih r → r.content

/-! ### Literal contents of the narrations (J = Jumua, W = Wujub, Pr = Prescribed) -/

/-- H1 (Manṣūr): five or more → they hold Friday prayer; fewer than five → no Friday prayer. -/
abbrev H1c (J : Nat → Prop) : Prop := (∀ n, 5 ≤ n → J n) ∧ (∀ n, n < 5 → ¬ J n)

/-- H2 (Zurāra): no sermon/Friday prayer for fewer than five (the Imam and four). -/
abbrev H2c (J : Nat → Prop) : Prop := ∀ n, n < 5 → ¬ J n

/-- H3 (Abū al-ʿAbbās), literal and unresolved: the minimum is seven, or five. -/
abbrev H3c (J : Nat → Prop) : Prop := Minimum J 7 ∨ Minimum J 5

/-- H4 (ʿUmar b. Yazīd), literal: when they are seven, they are commanded to pray in congregation. -/
abbrev H4c (Pr : Nat → Prop) : Prop := ∀ n, 7 ≤ n → Pr n

/-- H5 (Muḥammad b. Muslim), literal: obligatory on seven, not obligatory on fewer. -/
abbrev H5c (W : Nat → Prop) : Prop := Minimum W 7

def rH1 (J : Nat → Prop) : Report := ⟨H1c J⟩
def rH2 (J : Nat → Prop) : Report := ⟨H2c J⟩
def rH3 (J : Nat → Prop) : Report := ⟨H3c J⟩

/-! ## 2. Elementary lemmas -/

theorem minimum_unique {P : Nat → Prop} {j k : Nat}
    (hj : Minimum P j) (hk : Minimum P k) : j = k := by
  obtain ⟨hPj, hbj⟩ := hj
  obtain ⟨hPk, hbk⟩ := hk
  by_cases h : j < k
  · exact absurd hPj (hbk j h)
  · by_cases h' : k < j
    · exact absurd hPk (hbj k h')
    · omega

theorem five_seven_incompatible {P : Nat → Prop}
    (h5 : Minimum P 5) (h7 : Minimum P 7) : False := by
  have h := minimum_unique h5 h7
  omega

theorem minimum_congr {P Q : Nat → Prop} {k : Nat}
    (h : ∀ n, P n ↔ Q n) (hm : Minimum P k) : Minimum Q k := by
  obtain ⟨hk, hb⟩ := hm
  exact ⟨(h k).1 hk, fun n hn hq => hb n hn ((h n).2 hq)⟩

/-! ## 3. Matn layer (Q1, O1, SO1, JF1, Ref1) -/

section Matn
variable (Jumua : Nat → Prop) (Prefers : Prop → Prop → Prop)

/-- O1 [SRC]: the number is five, the Imam being one of them. -/
abbrev O1 : Prop := Minimum Jumua 5

/-- SO1 [SRC]: "وقيل : سبعة" (unattributed). -/
abbrev SO1 : Prop := Minimum Jumua 7

/-- JF1 [SRC]: "والأول أشبه" — a preference, kept as an uninterpreted relation. -/
abbrev JF1 : Prop := Prefers (O1 Jumua) (SO1 Jumua)

/-- Derived: as stated in the matn, the two views cannot both hold. -/
theorem matn_views_exclusive : O1 Jumua → SO1 Jumua → False :=
  fun h5 h7 => five_seven_incompatible (P := Jumua) h5 h7
end Matn

/-! ## 4. Sharh: the dispute (P1, Q2) -/

/-- P1 [SRC]: a numerical threshold is a condition for the prayer. -/
abbrev P1 (J : Nat → Prop) : Prop := ∃ k, 0 < k ∧ ∀ n, J n → k ≤ n

/-- Q2 [SRC]: the question — what is the minimum? -/
abbrev Q2 (J : Nat → Prop) : Prop := ∃ k, Minimum J k

/-- Derived: the first view (SO2 = O1) is consistent with the agreed premise P1. -/
theorem O1_respects_P1 (J : Nat → Prop) : O1 J → P1 J := by
  intro h
  obtain ⟨_, hb⟩ := h
  refine ⟨5, by omega, ?_⟩
  intro n hn
  by_cases hle : 5 ≤ n
  · exact hle
  · exact absurd hn (hb n (by omega))

theorem O1_answers_Q2 (J : Nat → Prop) : O1 J → Q2 J := fun h => ⟨5, h⟩

/-! ## 5. First view: Res2 supports SO2 -/

section FirstView

/-- Res2 [SRC + RECON HP1]: from the graded narrations N1,N2,N3 to SO2.
    The annotation records AND(H1,H2,H3).  The derivation below only needs H1;
    H2 is redundant and H3 contributes nothing (see the two lemmas that follow). -/
theorem Res2_derives_SO2 (J : Nat → Prop) (Sahih : Report → Prop)
    (hHujja : Hujja Sahih)                                              -- [RECON HP1]
    (hN : Sahih (rH1 J) ∧ Sahih (rH2 J) ∧ Sahih (rH3 J)) :             -- [SRC] N1,N2,N3
    Minimum J 5 := by
  obtain ⟨n1, _, _⟩ := hN
  have c1 : H1c J := hHujja (rH1 J) n1
  obtain ⟨hge, hlt⟩ := c1
  exact ⟨hge 5 (Nat.le_refl 5), hlt⟩

/-- Under H1 the "seven" branch of H3 is excluded, leaving the "five" branch. -/
theorem H1_excludes_H3_seven (J : Nat → Prop) (h1 : H1c J) : ¬ Minimum J 7 := by
  intro h7
  obtain ⟨hge, hlt⟩ := h1
  exact five_seven_incompatible (P := J) ⟨hge 5 (Nat.le_refl 5), hlt⟩ h7

/-- Missing-premise result: H3, taken literally, does NOT by itself give SO2. -/
theorem H3_alone_does_not_give_five :
    ¬ (∀ J : Nat → Prop, H3c J → Minimum J 5) := by
  intro h
  have h7 : H3c (fun n => 7 ≤ n) :=
    Or.inl ⟨Nat.le_refl 7, fun n hn (h' : 7 ≤ n) => by omega⟩
  obtain ⟨h5, _⟩ := h _ h7
  have h5' : 7 ≤ 5 := h5
  omega

end FirstView

/-! ## 6. Second view: the jamʿ (Res3), SO3, C1 -/

section SecondView

/-- [RECON HP2] The wording "لا جمعة" of H1/H2 negates absolute obligation (Wujub).
    Source support: I1 says this of H6's identical wording; extension to H1/H2 is reconstructed. -/
abbrev BridgeJW (J W : Nat → Prop) : Prop := ∀ n, J n ↔ W n

/-- I1 [SRC]: absolute obligation covers both ʿaynī and takhyīrī obligation. -/
abbrev I1 (W A T : Nat → Prop) : Prop := ∀ n, W n ↔ A n ∨ T n

/-- SO3 [SRC]: seven for the ʿaynī obligation, five for the takhyīrī obligation. -/
abbrev SO3 (A T : Nat → Prop) : Prop := Minimum A 7 ∧ Minimum T 5

/-- Derived: the narrations read literally are in conflict (the "تنافي" Res3 addresses). -/
theorem literal_conflict (J W : Nat → Prop)
    (hJW : BridgeJW J W)                  -- [RECON HP2]
    (h5 : Minimum J 5)                    -- from H1 (see Res2_derives_SO2)
    (h7 : H5c W) :                        -- H5 read literally
    False :=
  five_seven_incompatible (P := W) (minimum_congr hJW h5) h7

/-- Res3 [SRC jamʿ + RECON HP2, HP3]: the reconciliation yields SO3.
    hFive  : five-narrations (H1/H2) as a threshold of absolute obligation (via HP2)
    hSevenA: seven-narrations (H4/H5) read as speaking of the ʿaynī obligation  [RECON HP3] -/
theorem Res3_derives_SO3 (W A T : Nat → Prop)
    (hI1 : I1 W A T)                      -- [SRC] I1
    (hFive : Minimum W 5)
    (hSevenA : Minimum A 7) :             -- [RECON HP3]
    SO3 A T := by
  obtain ⟨hA7, hAb⟩ := hSevenA
  obtain ⟨hW5, hWb⟩ := hFive
  refine ⟨⟨hA7, hAb⟩, ?_, ?_⟩
  · rcases (hI1 5).1 hW5 with hA | hT
    · exact absurd hA (hAb 5 (by omega))
    · exact hT
  · intro n hn hT
    exact hWb n hn ((hI1 n).2 (Or.inr hT))

/-- Full chain: graded H1 (N1) + HP1 + HP2 + HP3 + I1  ⟹  SO3. -/
theorem Res3_full (J W A T : Nat → Prop) (Sahih : Report → Prop)
    (hHujja : Hujja Sahih)                -- [RECON HP1]
    (hJW : BridgeJW J W)                  -- [RECON HP2]
    (hI1 : I1 W A T)                      -- [SRC]
    (n1 : Sahih (rH1 J))                  -- [SRC] N1
    (hSevenA : Minimum A 7) :             -- [RECON HP3]
    SO3 A T := by
  have c1 : H1c J := hHujja (rH1 J) n1
  obtain ⟨hge, hlt⟩ := c1
  have h5J : Minimum J 5 := ⟨hge 5 (Nat.le_refl 5), hlt⟩
  exact Res3_derives_SO3 W A T hI1 (minimum_congr hJW h5J) hSevenA

/-- Converse used by C1: SO3 gives the absolute minimum five. -/
theorem SO3_entails_wujub_five (W A T : Nat → Prop)
    (hI1 : I1 W A T) (h : SO3 A T) : Minimum W 5 := by
  obtain ⟨⟨_, hAb⟩, hT5, hTb⟩ := h
  refine ⟨(hI1 5).2 (Or.inr hT5), ?_⟩
  intro n hn hW
  rcases (hI1 n).1 hW with hA | hT
  · exact hAb n (by omega) hA
  · exact hTb n hn hT

/-- [RECON HP5] Apparent (ẓāhir) reading of H6: "على سبعة" bounds absolute obligation from
    below by seven, and "لا جمعة لأقل من خمسة" is read as fixing five as sufficient. -/
abbrev H6_apparent (W : Nat → Prop) : Prop := (∀ n, W n → 7 ≤ n) ∧ W 5

theorem H6_apparent_conflict (W : Nat → Prop) : ¬ H6_apparent W := by
  rintro ⟨h7, h5⟩
  have h := h7 5 h5
  omega

/-- C1 [SRC]: under the reconciliation (Res3, SO3) with I1, the conflict disappears:
    ʿaynī minimum is seven, absolute minimum is five, and absolute obligation is
    not bounded below by seven. -/
theorem C1_conflict_removed (W A T : Nat → Prop)
    (hI1 : I1 W A T) (hSO3 : SO3 A T) :
    Minimum A 7 ∧ Minimum W 5 ∧ ¬ (∀ n, W n → 7 ≤ n) := by
  have hW5 := SO3_entails_wujub_five W A T hI1 hSO3
  obtain ⟨hA, hT⟩ := hSO3
  obtain ⟨hT5, _⟩ := hT
  refine ⟨hA, hW5, ?_⟩
  intro h
  have h57 := h 5 ((hI1 5).2 (Or.inr hT5))
  omega

/-- The reconciled reading is satisfiable (witness model). -/
theorem reconciled_reading_satisfiable :
    ∃ (A T W : Nat → Prop),
      I1 W A T ∧ Minimum A 7 ∧ Minimum T 5 ∧ Minimum W 5 := by
  refine ⟨fun n => 7 ≤ n, fun n => 5 ≤ n ∧ n < 7, fun n => 5 ≤ n, ?_, ?_, ?_, ?_⟩
  · intro n
    show 5 ≤ n ↔ 7 ≤ n ∨ (5 ≤ n ∧ n < 7)
    omega
  · exact ⟨Nat.le_refl 7, fun n hn (h : 7 ≤ n) => by omega⟩
  · exact ⟨⟨Nat.le_refl 5, by omega⟩, fun n hn (h : 5 ≤ n ∧ n < 7) => by omega⟩
  · exact ⟨Nat.le_refl 5, fun n hn (h : 5 ≤ n) => by omega⟩

/-- Missing-premise result: H4 read literally (with HP4 "command ⇒ obligation") does not
    exclude five as the minimum, so "indicating seven" is not derivable from H4 alone. -/
theorem H4_literal_does_not_exclude_five :
    ∃ (W Pr : Nat → Prop),
      Minimum W 5 ∧ H4c Pr ∧ (∀ n, Pr n → W n) := by
  refine ⟨fun n => 5 ≤ n, fun n => 7 ≤ n, ?_, ?_, ?_⟩
  · exact ⟨Nat.le_refl 5, fun n hn (h : 5 ≤ n) => by omega⟩
  · exact fun n hn => hn
  · intro n (h : 7 ≤ n)
    show 5 ≤ n
    omega

/-! ## 7. Relation between the two views -/

/-- With HP2, SO3 entails the first view's threshold O1: both agree on the absolute minimum. -/
theorem SO3_entails_O1_given_HP2 (J W A T : Nat → Prop)
    (hJW : BridgeJW J W) (hI1 : I1 W A T) (hSO3 : SO3 A T) : O1 J :=
  minimum_congr (fun n => (hJW n).symm) (SO3_entails_wujub_five W A T hI1 hSO3)

/-- If the first view is read as "five for the ʿaynī obligation" (NOT stated in the source),
    it is incompatible with SO3. -/
theorem first_view_ayni_reading_incompatible (A T : Nat → Prop)
    (hA5 : Minimum A 5) (hSO3 : SO3 A T) : False :=
  five_seven_incompatible (P := A) hA5 hSO3.1

end SecondView

end Record12

#print axioms Record12.Res2_derives_SO2
#print axioms Record12.Res3_full
#print axioms Record12.C1_conflict_removed
