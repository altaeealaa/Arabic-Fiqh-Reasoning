-- Q1:
-- How should established liability be discharged when
-- the amount is known and the owner is unknown among
-- a finite set of possible owners?

-- Case conditions
variable (OwnerAmongFiniteSet : Prop)

-- Candidate answers
variable (Cl1 Cl2 Cl3 Cl4 : Prop)

-- Res2: classify the case as majhul al-malik,
-- then use the applicable rule to support charity.
variable (FallsUnderMajhulAlMalik : Prop)
variable (CharitySolutionPermitted : Prop)
variable (OwnerUnreachable : Prop)
variable (KnownButUndeliverable : Prop)


theorem Cl2_claimant
    (Res2 : OwnerAmongFiniteSet → FallsUnderMajhulAlMalik)
    (majhul_ruling : FallsUnderMajhulAlMalik → CharitySolutionPermitted)
    (hOwner : OwnerAmongFiniteSet) : CharitySolutionPermitted :=
  majhul_ruling (Res2 hOwner)

theorem Cl2_rebuttal
    (rule : FallsUnderMajhulAlMalik → OwnerUnreachable ∨ KnownButUndeliverable)
    (finiteCase : OwnerAmongFiniteSet → ¬ OwnerUnreachable ∧ ¬ KnownButUndeliverable)
    (charityOnlyIfMajhul :
      CharitySolutionPermitted → FallsUnderMajhulAlMalik) :
    OwnerAmongFiniteSet → ¬ CharitySolutionPermitted := by
  intro hFinite hCharity
  rcases rule (charityOnlyIfMajhul hCharity) with hNotReachable | hUnknown
  · exact (finiteCase hFinite).1 hNotReachable
  · exact (finiteCase hFinite).2 hUnknown


variable {OwnerAmongFiniteSet EvidenceGenerality QuraCoversCase
          QuraSolutionPermitted Mushkil TaklifClear Ehtiyat : Prop}

-- أخذا بإطلاق الأدلة
theorem Cl3_claimant
    (Res3 : EvidenceGenerality)
    (generality_covers : EvidenceGenerality → QuraCoversCase)
    (JF3 : QuraCoversCase → QuraSolutionPermitted)
    : QuraSolutionPermitted :=
  JF3 (generality_covers Res3)


theorem Cl3_rebuttal
    (Res13 : QuraCoversCase → Mushkil)    -- If Qura covers the case, then it is mushkil
    (I4 : Mushkil → ¬TaklifClear)
    (R6 : OwnerAmongFiniteSet → Ehtiyat)
    (ehtiyat_gives_clear_taklif : Ehtiyat → TaklifClear)
    (qura_only_if_covers : QuraSolutionPermitted → QuraCoversCase)
    (hFinite : OwnerAmongFiniteSet) :
    ¬QuraSolutionPermitted := by
  intro hQura
  have hCovers : QuraCoversCase := qura_only_if_covers hQura
  have hMushkil : Mushkil := Res13 hCovers
  have hNotClear : ¬TaklifClear := I4 hMushkil
  exact hNotClear (ehtiyat_gives_clear_taklif (R6 hFinite))

variable {IhtiyatHarms RulingItselfHarmful RulingNegatedByDarar : Prop}

theorem Darar_objection
    (Ob3 : IhtiyatHarms)
    (Ob3_application : IhtiyatHarms → RulingItselfHarmful)
    (FR2 : RulingItselfHarmful → RulingNegatedByDarar)
    (Res15 : RulingNegatedByDarar → ¬Ehtiyat)
    (C1 : ¬Ehtiyat → Mushkil)
    (R8 : Mushkil → QuraSolutionPermitted)
    : QuraSolutionPermitted := by
  have hHarmful : RulingItselfHarmful := Ob3_application Ob3
  have hNegated : RulingNegatedByDarar := FR2 hHarmful
  have hNotEhtiyat : ¬Ehtiyat := Res15 hNegated
  have hMushkil : Mushkil := C1 hNotEhtiyat
  exact R8 hMushkil


theorem Darar_rebuttal
    (I5 : RulingNegatedByDarar → RulingItselfHarmful)     -- [stated] the hadith negates only harm from the ruling itself
    (Ist5 : IhtiyatHarms)                                 -- [stated] the harm exists, arising on securing arrival
    (Res18 : IhtiyatHarms → ¬RulingItselfHarmful)         -- [stated] that harm is foreign to the shar'i ruling
    : ¬RulingNegatedByDarar := by
  intro hNeg
  have hItself : RulingItselfHarmful := I5 hNeg
  have hNot : ¬RulingItselfHarmful := Res18 Ist5
  exact hNot hItself

variable {AdlInsafRuleHolds SourceRuling ScientificPrereqPermitted
          DistributionPermitted DamanSettled NoCauseOfSukut HalfLiabilityRemains : Prop}
variable {SiraEstablished NarrationsExtend CertainLiabilityEstablished : Prop}

theorem Cl4_claimant
    (hAdl : AdlInsafRuleHolds)                     -- FR1: استناداً إلى قاعدة العدل والإنصاف
    (hSource : SourceRuling)                       -- جواز بذل المال لإيصاله (مقدمة وجودية)                    -- "كما تقدّم": the earlier argument for the similarity
    (Res4 : SourceRuling → ScientificPrereqPermitted)   --وقياساً للمقدّمة العلميّة على الوجودية
    (distribution_rule :
      AdlInsafRuleHolds ∧ ScientificPrereqPermitted → DistributionPermitted)  -- [implicit link]
    : DistributionPermitted := by
  have hScientific : ScientificPrereqPermitted := Res4 hSource
  exact distribution_rule ⟨hAdl, hScientific⟩

theorem Cl4_rebuttal
    --(zakat_rule : ZakatCondition → Ehtiyat)
    -- first reason: Res5, from Res6, Res7, Res8
    (Res6 : ¬SiraEstablished)                      -- إذ لم تثبت السيرة العقلائية ولا الشرعيّة
    (Res7 : ¬SourceRuling)                         -- والقياس المذكور مع الفارق
    (Res8 : ¬NarrationsExtend)                     -- والروايات خاصة بمواردها فلا يمكن التعدّي
    (rule_needs_a_basis :
      AdlInsafRuleHolds → SiraEstablished ∨ SourceRuling ∨ NarrationsExtend)
    -- second reason: Res9, explained by Res10 and Res11
    (Res11 : NoCauseOfSukut)                       -- لعدم الموجب لسقوطه
    (Res10 : DamanSettled → NoCauseOfSukut → HalfLiabilityRemains)  -- ضمان أحد النصفين باقٍ
    (rule_discharges : AdlInsafRuleHolds → ¬HalfLiabilityRemains)   --  Q1 asks for تبرأ الذمة
    (Pos1 : DamanSettled)                          -- مما استقر فيه الضمان على تمام المال
    -- bridge from the grounds to the claim
    (distribution_only_if_grounds :
      DistributionPermitted → AdlInsafRuleHolds ∧ ScientificPrereqPermitted)
    : ¬DistributionPermitted := by
  have hNotAdl : ¬AdlInsafRuleHolds := by
    intro hAdl
    rcases rule_needs_a_basis hAdl with h | h | h
    · exact Res6 h
    · exact Res7 h
    · exact Res8 h
  have Res9 : AdlInsafRuleHolds → ¬DamanSettled :=
    fun hAdl hDaman => rule_discharges hAdl (Res10 hDaman Res11)
  have _second_route : ¬AdlInsafRuleHolds := fun hAdl => Res9 hAdl Pos1
  intro hDist
  exact hNotAdl (distribution_only_if_grounds hDist).1

variable {CertainDischargeRequired FullSatisfactionRequired : Prop}

theorem Cl1_claimant
    (Fd1 : CertainLiabilityEstablished → CertainDischargeRequired)  -- الاشتغال اليقيني يستدعي الفراغ اليقيني
    (Res1 : CertainDischargeRequired → FullSatisfactionRequired)           -- تحصيلاً للفراغ عن عهدة الضمان
    (rule : OwnerAmongFiniteSet → CertainLiabilityEstablished)
    (hFinite : OwnerAmongFiniteSet)
    : FullSatisfactionRequired :=
  Res1 (Fd1 (rule hFinite))

theorem Q1_elimination
    (Q1_options : FullSatisfactionRequired ∨ CharitySolutionPermitted
                  ∨ QuraSolutionPermitted ∨ DistributionPermitted)         -- [stated] the four options (OR in Q1)
    (JF2 : ¬CharitySolutionPermitted)                                      -- result of Cl2_rebuttal
    (JF3 : ¬QuraSolutionPermitted)                                         -- result of Cl3_rebuttal
    (JF1 : ¬DistributionPermitted)                                         -- result of Cl4_rebuttal
    : FullSatisfactionRequired := by
  rcases Q1_options with h | h | h | h
  · exact h
  · exact absurd h JF2
  · exact absurd h JF3
  · exact absurd h JF1
