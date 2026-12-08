/-
  Experiment 1 — Stage 2: Zero-Shot Formalization of Arabic Fiqh Reasoning in Lean 4
  Target Record: Record 12 — Minimum Number of Participants for Friday Prayer (Ṣalāt al-Jumʿah)
  Source: Madārik al-Aḥkām, Vol. 4, pp. 27–29
  Toolchain target: Pure Lean 4 Core (no external imports, no sorry/admit/axioms)
-/

namespace FiqhRecord12

/-! ============================================================================
    SECTION 1: DEFINITIONS, DOMAIN PREDICATES, AND CORE PROPOSITIONS
    ============================================================================ -/

/-- Identifiers for the six transmitted reports cited in the source passage (H1–H6). -/
inductive ReportId where
  | H1_Mansur
  | H2_Zurarah1
  | H3_AbiAlAbbas
  | H4_UmarIbnYazid
  | H5_MuhammadIbnMuslim
  | H6_Zurarah2
  deriving DecidableEq, Repr

/-- Abstract jurisprudential domain for Record 12 (Q1, Q2).
    Separates validity, individual obligation (wujūb ʿaynī), optional obligation
    (wujūb takhyīrī), report attributes, and textual clauses without conflating camps. -/
structure FiqhDomain where
  -- Core legal predicates indexed by participant count n : Nat
  ValidJumah : Nat → Prop
  IncludesImam : Prop
  WujubAyni : Nat → Prop
  WujubTakhyiri : Nat → Prop

  -- Shared discourse/factual predicates (P1, P2)
  CountConditionAgreed : Prop
  TwoOpinionsInSchool : Prop

  -- Predicates for Camp 1 Route 1 (Res1: restricting the Quranic verse)
  QuranicVerseUnqualified : Prop
  AgreedMinIsFiveWithImam : Prop
  VerseQualifiedOnlyAt : Nat → Prop

  -- Predicates for report status and evidential content (H1–H6, Res2, Res3)
  Authentic : ReportId → Prop
  Probative : ReportId → Prop
  ReportEstablishesFiveWithImam : ReportId → Prop
  ReportIndicatesFive : ReportId → Prop
  ReportIndicatesSevenObligation : ReportId → Prop
  ReconciliationAvailable : Prop

  -- Textual content predicates preserving each hadith's exact scope
  H1_AffirmsJumah : Nat → Prop
  H1_NegatesJumah : Nat → Prop
  H2_SpecifiesImamAndFour : Prop
  H2_NegatesJumah : Nat → Prop
  H3_SufficientAtSevenOrFiveMin : Prop
  H4_ImperativeCongregationAtSeven : Prop
  H5_ObligatoryOnSevenNotFewer : Prop
  H6_ClauseA_ObligatoryOnSeven : Prop
  H6_ClauseB_NoJumahBelowFive : Prop
  H6_ClauseC_OneOfSevenLeadsAndPreaches : Prop

  -- Interpretive & evaluative predicates (I1, I2, C1, N1, JF1)
  H6_ClauseA_InterpretedAs : Prop → Prop
  H6_ClauseB_InterpretedAs : Prop → Prop
  ApparentTensionRemovedInH6 : Prop
  VirtuallyExplicitNoImamPresenceRequired : ReportId → Prop
  PreferFirstOverSecond : Prop

/-- Absolute obligation (مطلق الوجوب المتناول للعيني والتخييري) as defined in I1. -/
def AbsoluteWujub (D : FiqhDomain) (n : Nat) : Prop :=
  D.WujubAyni n ∨ D.WujubTakhyiri n

/-- Camp 1 ruling (SO2): five participants, one of whom is the imam, is the minimum. -/
def SO2_Ruling (D : FiqhDomain) : Prop :=
  D.IncludesImam ∧
  (∀ n : Nat, 5 ≤ n → D.ValidJumah n) ∧
  (∀ n : Nat, n < 5 → ¬ D.ValidJumah n)

/-- Principal matn fatwa (O1): substantively identical to SO2's ruling. -/
def O1_Ruling (D : FiqhDomain) : Prop :=
  SO2_Ruling D

/-- Camp 2 ruling (SO3): seven for individual obligation (wujūb ʿaynī),
    and five for optional obligation / absolute obligation (wujūb takhyīrī). -/
def SO3_Ruling (D : FiqhDomain) : Prop :=
  (∀ n : Nat, 7 ≤ n → D.WujubAyni n) ∧
  (∀ n : Nat, n < 7 → ¬ D.WujubAyni n) ∧
  (∀ n : Nat, 5 ≤ n → AbsoluteWujub D n) ∧
  (∀ n : Nat, n < 5 → ¬ AbsoluteWujub D n)

/-- Strict reading of Camp 1 on which five suffices for individual obligation (used to
    expose the logical incompatibility between strict SO2 and SO3). -/
def StrictSO2_Ayni (D : FiqhDomain) : Prop :=
  ∀ n : Nat, 5 ≤ n → D.WujubAyni n

/-- Intermediate reasoning step Res1: restricting the Quranic verse to 5 with the imam. -/
def Res1_Prop (D : FiqhDomain) : Prop :=
  D.VerseQualifiedOnlyAt 5 ∧ D.IncludesImam

/-- Intermediate reasoning step Res2: relying on an authentic tradition establishing 5. -/
def Res2_Prop (D : FiqhDomain) : Prop :=
  ∃ r : ReportId, D.Authentic r ∧ D.ReportEstablishesFiveWithImam r

/-- Existence of a probative report indicating five (left component of Res3). -/
def HasProbativeFiveReport (D : FiqhDomain) : Prop :=
  ∃ r : ReportId, D.Probative r ∧ D.ReportIndicatesFive r

/-- Existence of a probative report indicating obligation at seven (right component of Res3). -/
def HasProbativeSevenReport (D : FiqhDomain) : Prop :=
  ∃ r : ReportId, D.Probative r ∧ D.ReportIndicatesSevenObligation r

/-- Intermediate reasoning step Res3: reconciling five-reports with seven-reports. -/
def Res3_Prop (D : FiqhDomain) : Prop :=
  HasProbativeFiveReport D ∧ HasProbativeSevenReport D ∧ D.ReconciliationAvailable

/-- Intermediate interpretation I1: H6's negation below 5 negates absolute obligation. -/
def I1_Prop (D : FiqhDomain) : Prop :=
  D.H6_ClauseB_InterpretedAs (∀ n : Nat, n < 5 → ¬ AbsoluteWujub D n)

/-- Intermediate interpretation I2: H6's affirmation at 7 affirms individual obligation. -/
def I2_Prop (D : FiqhDomain) : Prop :=
  D.H6_ClauseA_InterpretedAs (∀ n : Nat, 7 ≤ n → D.WujubAyni n)

/-- Evaluation N1: H6 is virtually explicit in not requiring the Imam or his deputy. -/
def N1_Prop (D : FiqhDomain) : Prop :=
  D.VirtuallyExplicitNoImamPresenceRequired .H6_Zurarah2


/-! ============================================================================
    SECTION 2: SOURCE-SUPPORTED ASSUMPTIONS (STRICTLY FAITHFUL TO RECORD 12)
    ============================================================================ -/

/-- H1 (Ṣaḥīḥat Manṣūr): Authentic; ≥ 5 holds Friday prayer, < 5 has no Friday prayer. -/
structure H1_Evidence (D : FiqhDomain) where
  authentic : D.Authentic .H1_Mansur
  affirms_ge_five : ∀ n : Nat, 5 ≤ n → D.H1_AffirmsJumah n
  negates_lt_five : ∀ n : Nat, n < 5 → D.H1_NegatesJumah n

/-- H2 (Ṣaḥīḥat Zurārah 1): Authentic; no sermon/Jumʿah/two rakʿahs for < 5 (imam + 4). -/
structure H2_Evidence (D : FiqhDomain) where
  authentic : D.Authentic .H2_Zurarah1
  imam_and_four : D.H2_SpecifiesImamAndFour
  negates_lt_five : ∀ n : Nat, n < 5 → D.H2_NegatesJumah n

/-- H3 (Ṣaḥīḥat Abī al-ʿAbbās): Authentic; lowest sufficient number is 7, or 5 as lowest. -/
structure H3_Evidence (D : FiqhDomain) where
  authentic : D.Authentic .H3_AbiAlAbbas
  seven_or_five_min : D.H3_SufficientAtSevenOrFiveMin

/-- H4 (Ṣaḥīḥat ʿUmar b. Yazīd): Authentic; if 7 on Friday, let them pray in congregation. -/
structure H4_Evidence (D : FiqhDomain) where
  authentic : D.Authentic .H4_UmarIbnYazid
  imperative_at_seven : D.H4_ImperativeCongregationAtSeven

/-- H5 (Riwāyat Muḥammad b. Muslim): Obligatory on 7 Muslims, not obligatory on fewer.
    Note: Explicitly introduced as "riwāyah", not graded "ṣaḥīḥah" in the source. -/
structure H5_Evidence (D : FiqhDomain) where
  obligatory_on_seven_not_fewer : D.H5_ObligatoryOnSevenNotFewer

/-- H6 (Ṣaḥīḥat Zurārah 2): Authentic; (A) obligatory on 7, (B) no Jumʿah for < 5
    including the imam, (C) when 7 gather without fear, one leads and delivers sermon. -/
structure H6_Evidence (D : FiqhDomain) where
  authentic : D.Authentic .H6_Zurarah2
  clauseA_obligatory_on_seven : D.H6_ClauseA_ObligatoryOnSeven
  clauseB_no_jumah_below_five : D.H6_ClauseB_NoJumahBelowFive
  clauseC_one_of_seven_leads_and_preaches : D.H6_ClauseC_OneOfSevenLeadsAndPreaches

/-- All shared source-supported premises and reports stated in Record 12. -/
structure SharedSourcePremises (D : FiqhDomain) where
  p1_count_required : D.CountConditionAgreed
  p2_two_opinions : D.TwoOpinionsInSchool
  h1 : H1_Evidence D
  h2 : H2_Evidence D
  h3 : H3_Evidence D
  h4 : H4_Evidence D
  h5 : H5_Evidence D
  h6 : H6_Evidence D

/-- Disjunctive bundle representing OR(H1, H2, H3). -/
def FiveEvidenceDisjunction (D : FiqhDomain) : Prop :=
  Nonempty (H1_Evidence D) ∨ Nonempty (H2_Evidence D) ∨ Nonempty (H3_Evidence D)

/-- Disjunctive bundle representing OR(H4, H5, H6). -/
def SevenEvidenceDisjunction (D : FiqhDomain) : Prop :=
  Nonempty (H4_Evidence D) ∨ Nonempty (H5_Evidence D) ∨ Nonempty (H6_Evidence D)


/-! ============================================================================
    SECTION 3: RECONSTRUCTED HIDDEN PREMISES (SEPARATED BY CAMP)
    Every field below is reconstructed to bridge an implicit inferential step
    in the source passage and is NOT directly stated verbatim by the author.
    ============================================================================ -/

/-- Reconstructed hidden premises required to formalize Camp 1's arguments (SO2). -/
structure Camp1_ReconstructedPremises (D : FiqhDomain) where
  /-- [RECONSTRUCTED HP1] Bridges P1 → Res1: The referenced Quranic verse is unqualified
      with respect to participant count prior to qualification (taqyīd). -/
  hp1_unqualified_verse : D.QuranicVerseUnqualified

  /-- [RECONSTRUCTED HP2] Bridges P1 → Res1: The agreed-upon minimum (mawḍiʿ al-wifāq)
      across juristic opinions is five participants including the imam. -/
  hp2_agreed_min_five_with_imam : D.AgreedMinIsFiveWithImam

  /-- [RECONSTRUCTED HP3a] Bridges P1 → Res1 (الاقتصار على القدر المتيقن):
      Qualifying an unqualified verse based on consensus on a count condition restricts
      the qualification strictly to the agreed-upon minimum (5, including the imam). -/
  hp3a_iqtisar_rule :
    D.QuranicVerseUnqualified →
    D.CountConditionAgreed →
    D.AgreedMinIsFiveWithImam →
    Res1_Prop D

  /-- [RECONSTRUCTED HP3b] Bridges Res1 → SO2: A verse qualified solely at minimum 5
      with the imam establishes SO2_Ruling (valid at ≥ 5, invalid at < 5, with imam). -/
  hp3b_qualified_verse_effect :
    Res1_Prop D → SO2_Ruling D

  /-- [RECONSTRUCTED HP4] Bridges Res2 → SO2 (حجية الخبر الصحيح):
      An authentic tradition whose purport establishes 5 with the imam legally
      establishes SO2_Ruling. -/
  hp4_hujjiyyat_sahih :
    ∀ r : ReportId, D.Authentic r → D.ReportEstablishesFiveWithImam r → SO2_Ruling D

  /-- [RECONSTRUCTED HP5a] Bridges H1 → Res2: Supplies implicit imam inclusion alongside
      H1's explicit ≥ 5 affirmation and < 5 negation. -/
  hp5a_h1_bridge :
    (∀ n : Nat, 5 ≤ n → D.H1_AffirmsJumah n) →
    (∀ n : Nat, n < 5 → D.H1_NegatesJumah n) →
    D.ReportEstablishesFiveWithImam .H1_Mansur

  /-- [RECONSTRUCTED HP5b] Bridges H2 → Res2: Supplies implicit positive sufficiency at ≥ 5
      (mafhūm) alongside H2's explicit imam-and-four specification and < 5 negation. -/
  hp5b_h2_bridge :
    D.H2_SpecifiesImamAndFour →
    (∀ n : Nat, n < 5 → D.H2_NegatesJumah n) →
    D.ReportEstablishesFiveWithImam .H2_Zurarah1

  /-- [RECONSTRUCTED HP5c] Bridges H3 → Res2: Supplies implicit imam inclusion and < 5
      negation from H3's statement that five is the lowest sufficient number. -/
  hp5c_h3_bridge :
    D.H3_SufficientAtSevenOrFiveMin →
    D.ReportEstablishesFiveWithImam .H3_AbiAlAbbas

/-- Reconstructed hidden premises required to formalize Camp 2's arguments (SO3, C1, N1). -/
structure Camp2_ReconstructedPremises (D : FiqhDomain) where
  /-- [RECONSTRUCTED HP4'] Authentic reports are probative (حجة) for reconciliation. -/
  hp4_authentic_is_probative :
    ∀ r : ReportId, D.Authentic r → D.Probative r

  /-- [RECONSTRUCTED HP5a'] H1 indicates consideration of five (for Res3). -/
  hp5a_five_indication_h1 :
    (∀ n : Nat, 5 ≤ n → D.H1_AffirmsJumah n) →
    (∀ n : Nat, n < 5 → D.H1_NegatesJumah n) →
    D.ReportIndicatesFive .H1_Mansur

  /-- [RECONSTRUCTED HP5b'] H2 indicates consideration of five (for Res3). -/
  hp5b_five_indication_h2 :
    D.H2_SpecifiesImamAndFour →
    (∀ n : Nat, n < 5 → D.H2_NegatesJumah n) →
    D.ReportIndicatesFive .H2_Zurarah1

  /-- [RECONSTRUCTED HP5c'] H3 indicates consideration of five (for Res3). -/
  hp5c_five_indication_h3 :
    D.H3_SufficientAtSevenOrFiveMin →
    D.ReportIndicatesFive .H3_AbiAlAbbas

  /-- [RECONSTRUCTED HP6] Bridges Res3 → SO3 (الجمع بين الأخبار):
      When probative reports indicate 5 and probative reports indicate obligation at 7
      and a coherent legal distinction is available, reconcile them via SO3_Ruling. -/
  hp6_reconciliation_rule :
    Res3_Prop D → SO3_Ruling D

  /-- [RECONSTRUCTED HP7] Bridges Res3: Availability of the legal distinction between
      individual obligation (wujūb ʿaynī) and optional obligation (wujūb takhyīrī). -/
  hp7_reconciliation_available :
    D.ReconciliationAvailable

  /-- [RECONSTRUCTED HP8a] Bridges H4 → Res3: The imperative "فليصلوا" in H4 indicates
      obligation (ظهور الأمر في الوجوب) at seven. -/
  hp8a_h4_imperative_to_wujub :
    D.H4_ImperativeCongregationAtSeven →
    D.ReportIndicatesSevenObligation .H4_UmarIbnYazid

  /-- [RECONSTRUCTED HP8b] Bridges H5 → Res3: Assumes probative acceptability of H5
      despite the passage labeling it only "riwāyah" rather than "ṣaḥīḥah". -/
  hp8b_h5_probative :
    D.Probative .H5_MuhammadIbnMuslim

  /-- [RECONSTRUCTED HP8c] Bridges H5 → Res3: H5's explicit wording ("تجب") indicates
      obligation at seven. -/
  hp8c_h5_seven_obligation :
    D.H5_ObligatoryOnSevenNotFewer →
    D.ReportIndicatesSevenObligation .H5_MuhammadIbnMuslim

  /-- [RECONSTRUCTED HP8d] Bridges H6 → Res3: H6's Clause A ("على سبعة نفر") indicates
      obligation at seven. -/
  hp8d_h6_seven_obligation :
    D.H6_ClauseA_ObligatoryOnSeven →
    D.ReportIndicatesSevenObligation .H6_Zurarah2

  /-- [RECONSTRUCTED HP9a] Bridges AND(SO3, H6) → I1: Applying SO3's distinction interprets
      H6's Clause B ("no Jumʿah below 5") as negating absolute obligation below 5. -/
  hp9a_i1_interpret_clauseB :
    SO3_Ruling D → D.H6_ClauseB_NoJumahBelowFive → I1_Prop D

  /-- [RECONSTRUCTED HP9b] Bridges AND(SO3, H6) → I2: Applying SO3's distinction interprets
      H6's Clause A ("obligatory on 7") as affirming individual obligation at 7. -/
  hp9b_i2_interpret_clauseA :
    SO3_Ruling D → D.H6_ClauseA_ObligatoryOnSeven → I2_Prop D

  /-- [RECONSTRUCTED HP9c] Bridges AND(Res3, H6, I1, I2) → C1 (رفع التنافي):
      If Res3 yields interpretations I1 and I2 for H6's clauses, and those two legal
      modalities are formally consistent across all participant counts n : Nat,
      then the apparent textual contradiction in H6 is removed. -/
  hp9c_tension_removal_rule :
    Res3_Prop D →
    H6_Evidence D →
    I1_Prop D →
    I2_Prop D →
    (∃ (ayni takhyiri : Nat → Prop),
      (∀ n : Nat, 7 ≤ n → ayni n) ∧
      (∀ n : Nat, n < 5 → ¬ (ayni n ∨ takhyiri n)) ∧
      (∀ n : Nat, ¬ (ayni n ∧ takhyiri n))) →
    D.ApparentTensionRemovedInH6

  /-- [RECONSTRUCTED HP10] Bridges H6 (Clause C) → N1: Permitting one of seven gathered
      Muslims (بعضهم) to lead and preach without stipulating the Imam or his deputy makes
      H6 virtually explicit (كالصريحة) that their presence is not required. -/
  hp10_no_imam_presence_bridge :
    D.H6_ClauseC_OneOfSevenLeadsAndPreaches → N1_Prop D


/-! ============================================================================
    SECTION 4: INTERMEDIATE LEMMAS & MAIN THEOREMS FOR CAMP 1 (SO2 / O1)
    ============================================================================ -/

/-- Intermediate Lemma (Res1): Derives Res1 from P1 and reconstructed HP1–HP3a. -/
theorem lemma_Res1 (D : FiqhDomain)
    (p1 : D.CountConditionAgreed)
    (c1 : Camp1_ReconstructedPremises D) :
    Res1_Prop D :=
  c1.hp3a_iqtisar_rule c1.hp1_unqualified_verse p1 c1.hp2_agreed_min_five_with_imam

/-- Route 1 derivation of SO2 from Res1. -/
theorem lemma_SO2_from_Res1 (D : FiqhDomain)
    (res1 : Res1_Prop D)
    (c1 : Camp1_ReconstructedPremises D) :
    SO2_Ruling D :=
  c1.hp3b_qualified_verse_effect res1

/-- Independent sub-route of Res2 via H1 (Ṣaḥīḥat Manṣūr). -/
theorem lemma_Res2_from_H1 (D : FiqhDomain)
    (h1 : H1_Evidence D)
    (c1 : Camp1_ReconstructedPremises D) :
    Res2_Prop D :=
  ⟨.H1_Mansur, h1.authentic, c1.hp5a_h1_bridge h1.affirms_ge_five h1.negates_lt_five⟩

/-- Independent sub-route of Res2 via H2 (Ṣaḥīḥat Zurārah 1). -/
theorem lemma_Res2_from_H2 (D : FiqhDomain)
    (h2 : H2_Evidence D)
    (c1 : Camp1_ReconstructedPremises D) :
    Res2_Prop D :=
  ⟨.H2_Zurarah1, h2.authentic, c1.hp5b_h2_bridge h2.imam_and_four h2.negates_lt_five⟩

/-- Independent sub-route of Res2 via H3 (Ṣaḥīḥat Abī al-ʿAbbās). -/
theorem lemma_Res2_from_H3 (D : FiqhDomain)
    (h3 : H3_Evidence D)
    (c1 : Camp1_ReconstructedPremises D) :
    Res2_Prop D :=
  ⟨.H3_AbiAlAbbas, h3.authentic, c1.hp5c_h3_bridge h3.seven_or_five_min⟩

/-- Intermediate Lemma (Res2): Preserves genuine disjunction OR(H1, H2, H3). -/
theorem lemma_Res2_from_disjunction (D : FiqhDomain)
    (h_any_five : FiveEvidenceDisjunction D)
    (c1 : Camp1_ReconstructedPremises D) :
    Res2_Prop D := by
  cases h_any_five with
  | inl h1 =>
    cases h1 with
    | intro ev1 => exact lemma_Res2_from_H1 D ev1 c1
  | inr h23 =>
    cases h23 with
    | inl h2 =>
      cases h2 with
      | intro ev2 => exact lemma_Res2_from_H2 D ev2 c1
    | inr h3 =>
      cases h3 with
      | intro ev3 => exact lemma_Res2_from_H3 D ev3 c1

/-- Route 2 derivation of SO2 from Res2 via حجية الخبر الصحيح (HP4). -/
theorem lemma_SO2_from_Res2 (D : FiqhDomain)
    (res2 : Res2_Prop D)
    (c1 : Camp1_ReconstructedPremises D) :
    SO2_Ruling D := by
  cases res2 with
  | intro r hr => exact c1.hp4_hujjiyyat_sahih r hr.1 hr.2

/-- Main Theorem for Camp 1 (SO2 / O1): Preserves genuine disjunction OR(Res1, Res2). -/
theorem theorem_SO2_from_either_route (D : FiqhDomain)
    (h_either : Res1_Prop D ∨ Res2_Prop D)
    (c1 : Camp1_ReconstructedPremises D) :
    SO2_Ruling D := by
  cases h_either with
  | inl res1 => exact lemma_SO2_from_Res1 D res1 c1
  | inr res2 => exact lemma_SO2_from_Res2 D res2 c1

/-- End-to-end Camp 1 instantiation via Route 1 (Res1), yielding O1_Ruling. -/
theorem theorem_O1_via_Route1 (D : FiqhDomain)
    (src : SharedSourcePremises D)
    (c1 : Camp1_ReconstructedPremises D) :
    O1_Ruling D :=
  theorem_SO2_from_either_route D (Or.inl (lemma_Res1 D src.p1_count_required c1)) c1

/-- End-to-end Camp 1 instantiation via Route 2 (Res2 using H1 as disjunct), yielding O1_Ruling. -/
theorem theorem_O1_via_Route2 (D : FiqhDomain)
    (src : SharedSourcePremises D)
    (c1 : Camp1_ReconstructedPremises D) :
    O1_Ruling D :=
  let h_disj : FiveEvidenceDisjunction D := Or.inl ⟨src.h1⟩
  theorem_SO2_from_either_route D (Or.inr (lemma_Res2_from_disjunction D h_disj c1)) c1


/-! ============================================================================
    SECTION 5: INTERMEDIATE LEMMAS & MAIN THEOREMS FOR CAMP 2 (Res3, SO3, I1, I2, C1, N1)
    ============================================================================ -/

/-- Left wing of Res3: Derives a probative five-report from OR(H1, H2, H3). -/
theorem lemma_five_report_from_disjunction (D : FiqhDomain)
    (h_any_five : FiveEvidenceDisjunction D)
    (c2 : Camp2_ReconstructedPremises D) :
    HasProbativeFiveReport D := by
  cases h_any_five with
  | inl h1 =>
    cases h1 with
    | intro ev1 =>
      exact ⟨.H1_Mansur,
        c2.hp4_authentic_is_probative .H1_Mansur ev1.authentic,
        c2.hp5a_five_indication_h1 ev1.affirms_ge_five ev1.negates_lt_five⟩
  | inr h23 =>
    cases h23 with
    | inl h2 =>
      cases h2 with
      | intro ev2 =>
        exact ⟨.H2_Zurarah1,
          c2.hp4_authentic_is_probative .H2_Zurarah1 ev2.authentic,
          c2.hp5b_five_indication_h2 ev2.imam_and_four ev2.negates_lt_five⟩
    | inr h3 =>
      cases h3 with
      | intro ev3 =>
        exact ⟨.H3_AbiAlAbbas,
          c2.hp4_authentic_is_probative .H3_AbiAlAbbas ev3.authentic,
          c2.hp5c_five_indication_h3 ev3.seven_or_five_min⟩

/-- Right wing of Res3: Derives a probative seven-report from OR(H4, H5, H6). -/
theorem lemma_seven_report_from_disjunction (D : FiqhDomain)
    (h_any_seven : SevenEvidenceDisjunction D)
    (c2 : Camp2_ReconstructedPremises D) :
    HasProbativeSevenReport D := by
  cases h_any_seven with
  | inl h4 =>
    cases h4 with
    | intro ev4 =>
      exact ⟨.H4_UmarIbnYazid,
        c2.hp4_authentic_is_probative .H4_UmarIbnYazid ev4.authentic,
        c2.hp8a_h4_imperative_to_wujub ev4.imperative_at_seven⟩
  | inr h56 =>
    cases h56 with
    | inl h5 =>
      cases h5 with
      | intro ev5 =>
        exact ⟨.H5_MuhammadIbnMuslim,
          c2.hp8b_h5_probative,
          c2.hp8c_h5_seven_obligation ev5.obligatory_on_seven_not_fewer⟩
    | inr h6 =>
      cases h6 with
      | intro ev6 =>
        exact ⟨.H6_Zurarah2,
          c2.hp4_authentic_is_probative .H6_Zurarah2 ev6.authentic,
          c2.hp8d_h6_seven_obligation ev6.clauseA_obligatory_on_seven⟩

/-- Intermediate Lemma (Res3): Preserves AND(OR(H1, H2, H3), OR(H4, H5, H6)). -/
theorem lemma_Res3 (D : FiqhDomain)
    (h_both : FiveEvidenceDisjunction D ∧ SevenEvidenceDisjunction D)
    (c2 : Camp2_ReconstructedPremises D) :
    Res3_Prop D :=
  ⟨lemma_five_report_from_disjunction D h_both.1 c2,
   lemma_seven_report_from_disjunction D h_both.2 c2,
   c2.hp7_reconciliation_available⟩

/-- Main Theorem for Camp 2 (SO3): Derives seven-ʿaynī / five-takhyīrī from Res3. -/
theorem theorem_SO3_main (D : FiqhDomain)
    (res3 : Res3_Prop D)
    (c2 : Camp2_ReconstructedPremises D) :
    SO3_Ruling D :=
  c2.hp6_reconciliation_rule res3

/-- Intermediate Lemma (I1): Derives I1 from AND(SO3, H6). -/
theorem lemma_I1 (D : FiqhDomain)
    (h_so3_h6 : SO3_Ruling D ∧ H6_Evidence D)
    (c2 : Camp2_ReconstructedPremises D) :
    I1_Prop D :=
  c2.hp9a_i1_interpret_clauseB h_so3_h6.1 h_so3_h6.2.clauseB_no_jumah_below_five

/-- Intermediate Lemma (I2): Derives I2 from AND(SO3, H6). -/
theorem lemma_I2 (D : FiqhDomain)
    (h_so3_h6 : SO3_Ruling D ∧ H6_Evidence D)
    (c2 : Camp2_ReconstructedPremises D) :
    I2_Prop D :=
  c2.hp9b_i2_interpret_clauseA h_so3_h6.1 h_so3_h6.2.clauseA_obligatory_on_seven

/-- Formal Arithmetic Consistency Witness for H6 under I1 and I2:
    Proves directly over Nat that assigning wujūb ʿaynī to n ≥ 7 and wujūb takhyīrī
    to 5 ≤ n < 7 satisfies Clause A (I2), satisfies Clause B (I1), and is disjoint
    for every participant count n : Nat. -/
theorem theorem_H6_concrete_model_consistent :
    ∃ (ayni takhyiri : Nat → Prop),
      (∀ n : Nat, 7 ≤ n → ayni n) ∧
      (∀ n : Nat, n < 5 → ¬ (ayni n ∨ takhyiri n)) ∧
      (∀ n : Nat, ¬ (ayni n ∧ takhyiri n)) :=
  ⟨fun n => 7 ≤ n,
   fun n => 5 ≤ n ∧ n < 7,
   ⟨fun _ h7 => h7,
    fun n hlt5 habs =>
      Or.elim habs
        (fun h7 =>
          Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt5 (Nat.le_trans (by decide : 5 ≤ 7) h7)))
        (fun h5 =>
          Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt5 h5.1)),
    fun n hboth =>
      Nat.lt_irrefl n (Nat.lt_of_lt_of_le hboth.2.2 hboth.1)⟩⟩

/-- Concrete witness for the intermediate zone (n = 5 and n = 6):
    optional obligation holds without individual obligation. -/
theorem theorem_H6_intermediate_zone_witness :
    let ayni : Nat → Prop := fun n => 7 ≤ n
    let takhyiri : Nat → Prop := fun n => 5 ≤ n ∧ n < 7
    (¬ ayni 5 ∧ takhyiri 5) ∧ (¬ ayni 6 ∧ takhyiri 6) :=
  ⟨⟨by decide, ⟨by decide, by decide⟩⟩, ⟨by decide, ⟨by decide, by decide⟩⟩⟩

/-- Corollary Theorem (C1): Derives removal of apparent contradiction in H6
    from AND(Res3, H6, I1, I2) and the verified consistency witness. -/
theorem theorem_C1_main (D : FiqhDomain)
    (res3 : Res3_Prop D)
    (h6 : H6_Evidence D)
    (i1 : I1_Prop D)
    (i2 : I2_Prop D)
    (c2 : Camp2_ReconstructedPremises D) :
    D.ApparentTensionRemovedInH6 :=
  c2.hp9c_tension_removal_rule res3 h6 i1 i2 theorem_H6_concrete_model_consistent

/-- End-to-end derivation of C1 from the full shared source bundle and Camp 2 premises. -/
theorem theorem_C1_end_to_end (D : FiqhDomain)
    (src : SharedSourcePremises D)
    (c2 : Camp2_ReconstructedPremises D) :
    D.ApparentTensionRemovedInH6 :=
  let h_both : FiveEvidenceDisjunction D ∧ SevenEvidenceDisjunction D :=
    ⟨Or.inl ⟨src.h1⟩, Or.inr (Or.inr ⟨src.h6⟩)⟩
  let res3 : Res3_Prop D := lemma_Res3 D h_both c2
  let so3 : SO3_Ruling D := theorem_SO3_main D res3 c2
  let i1 : I1_Prop D := lemma_I1 D ⟨so3, src.h6⟩ c2
  let i2 : I2_Prop D := lemma_I2 D ⟨so3, src.h6⟩ c2
  theorem_C1_main D res3 src.h6 i1 i2 c2

/-- Textual Evaluation Theorem (N1): Derives from H6 (Clause C) that H6 is virtually
    explicit in not requiring the presence of the Imam or his deputy. -/
theorem theorem_N1_main (D : FiqhDomain)
    (h6 : H6_Evidence D)
    (c2 : Camp2_ReconstructedPremises D) :
    N1_Prop D :=
  c2.hp10_no_imam_presence_bridge h6.clauseC_one_of_seven_leads_and_preaches


/-! ============================================================================
    SECTION 6: COMPETING OPINIONS CLASH & NON-DERIVABILITY OF JF1
    ============================================================================ -/

/-- Logical Clash Theorem: Under a strict reading of SO2 asserting individual obligation
    at n = 5, Camp 1 and Camp 2 are logically incompatible (witnessed at n = 5). -/
theorem theorem_Camp1_Strict_vs_Camp2_Clash (D : FiqhDomain)
    (h_strict_so2 : StrictSO2_Ayni D)
    (h_so3 : SO3_Ruling D) :
    False := by
  have h5_ayni : D.WujubAyni 5 := h_strict_so2 5 (by decide)
  have h5_not_ayni : ¬ D.WujubAyni 5 := h_so3.2.1 5 (by decide)
  exact h5_not_ayni h5_ayni

/-- Conditional Schema for JF1 ("والأول أشبه"):
    JF1 CANNOT be derived from SharedSourcePremises + Camp1 + Camp2 alone because the
    commentator supplies no comparative weighing (tarjīḥ) refuting SO3.
    This theorem exposes the exact unstated preference premise that would be required. -/
theorem theorem_JF1_conditional_on_unstated_tarjih (D : FiqhDomain)
    (so2 : SO2_Ruling D)
    (so3 : SO3_Ruling D)
    (hp_unstated_tarjih : SO2_Ruling D → SO3_Ruling D → D.PreferFirstOverSecond) :
    D.PreferFirstOverSecond :=
  hp_unstated_tarjih so2 so3

end FiqhRecord12
